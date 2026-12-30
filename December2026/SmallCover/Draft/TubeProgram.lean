import SmallCover.Draft.CommonRefinement

/-! Assembly of the thickening from the incidence table. The black box used here is the common subdivision of an arbitrary family of rational polytopes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 500000

open Events Grid Set Ray
variable {E V : Type} [DecidableEq E] [DecidableEq V] {A : Finset Class}
  (H : E → Class → V) {W : List (Wire E A)} {e : ℚ} {B : ℕ}

/-- Per input wire there are two endpoint records, 16 signed corners and
three coordinates per corner. Deduplication scans the 2m endpoint list.
Each lookup for a corner may rescan this entire list. Fixed arithmetic is
evaluated on signed words with space for unreduced intermediate products. -/
def printerCost (B m : ℕ) :=
  bitCharge (256*(recordWidth B m+1))
    (64*(2*m+1)^2 + m*16*3*(512+64*(2*m+1)))

def buildHulls (W : List (Wire E A)) (e : ℚ) : Hulls (Wire E A) :=
  ⟨outputDen e (roster H W).length,emit H W e⟩
def tubeProgram (S : Subdivision) (W : List (Wire E A)) (e : ℚ) (B : ℕ) : Run (List Triple) :=
  let data := buildHulls H W e
  let r := assemble S W data
  ⟨r.val,printerCost B W.length+r.work⟩
def thickeningTime (S : Subdivision) (B m : ℕ) :=
  printerCost B m+assemblyTime m (overlayBudget S.C S.degree m (recordWidth B m))

variable [Fintype E]
theorem tube_boundary (S : Subdivision) (all : ∀ w, w ∈ W)
    (r : RangeOK A (e:ℝ)) (B : ℕ) :
    Complex3.MeshOf (tubeProgram H S W e B).val (bodyUnion H W e) ∧
    Triangulated (tubeProgram H S W e B).val.get (charts '' bodyUnion H W e) := by
  letI := listTags (roster H W)
  have g : closure (interior (bodyUnion H W e)) = bodyUnion H W e := by
    rw [emitted_solid H all r]
    exact solid_regular _
  have p : 0 < (buildHulls H W e).den := by
    change 0 < outputDen e (roster H W).length
    rw [roster_length H all,out_cast]
    exact (width_den_bound H A r.hp).1
  have d := (assembly_exact S W _ all p g).1
  exact ⟨d,mesh_export d⟩

theorem tube_geometry [Nonempty E] (all : ∀ w, w ∈ W)
    (r : RangeOK A (e:ℝ)) (ne : A.Nonempty) :
    letI := listTags (roster H W)
    let P := bodyUnion H W e
    let v := position H A (e:ℝ)
    let t := (width H A (e:ℝ):ℝ)
    IsCompact P ∧ SpherePatches P ∧ IsConnected (interior P) ∧ closure (interior P) = P ∧
      P ⊆ Cube (fun _ => -5/8-2*((e:ℝ)/100)) 2 ∧
      Set.InjOn v (↑(activeNodes H A)) ∧ 0 < t ∧ t < (e:ℝ)/100 ∧
      (∀ i, decodeHull H W e i = Metric.cthickening t (axis H v i)) ∧
      (∀ a i, v (.tip a) ∈ decodeHull H W e i → i = .inl a) ∧
      (∀ i j, i ≠ j → ∀ x ∈ decodeHull H W e i ∩ decodeHull H W e j,
        ∃ u, onWire H i u ∧ onWire H j u ∧ near ((e:ℝ)/200) x (v u)) := by
  letI := listTags (roster H W)
  intro P v t
  have d : P = (realizationOf H r).solid := emitted_solid H all r
  obtain ⟨cp,a,b,c,g,tip,_⟩ := constructed_gap H r ne
  have h := width_safe H r
  rw [d]
  refine ⟨cp,a,b,c,g,vertices_distinct H A ne r,h.pos,h.thin,fun i => decode_eq H all r i,
    ?_,?_⟩
  · intro z i m
    rw [decode_eq H all r i] at m
    exact tip z i m
  intro i j u x m
  rw [decode_eq H all r i,decode_eq H all r j] at m
  exact strict_joint H r i j x m.1 m.2 u

end SmallCover.Draft.Stars
