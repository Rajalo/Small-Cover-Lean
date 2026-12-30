import SmallCover.Draft.FullCells
import SmallCover.Draft.PolygonSamples
import SmallCover.Draft.OriginFrame

/-! Read interior labels from rational ray tests on open cells. For every lower-dimensional cell, inspect the incident chambers. All indexing and incidence tests are performed on the list of realized sign strings. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Grid.DistrictData Lattice
variable {n B : ℕ} (E : Fin n → Edge) (L : Finset ℤ) {P : Set Plane}

def point (i : IndexOf E L) : Plane := (pick E L i 0,pick E L i 1)
def odd (i : IndexOf E L) :=
  decide ((Finset.univ.filter fun j => edgeRay (E j) (pick E L i 0) (pick E L i 1) = true).card % 2 = 1)
def array : Overlay (points (rows E L) (start n L)).card where
  face := leFace (rows E L) (start n L)
  inside := interiorTest (rows E L) (start n L) (odd E L)
  above i r z := decide ((z:ℚ) < pick E L i r.castSucc)
  below i r z := decide (pick E L i r.castSucc < (z:ℚ))

variable {E}
theorem odd_iff (h : Boundary E P) (inp : Presented E P)
    (j : IndexOf E L) (g : full (rows E L) (start n L) j)
    (x) (m : x ∈ cell E L j) : odd E L j = true ↔ x ∈ interior (polyXY P) := by
  have a := (clear_iff _ _ (sample_in _ _ j)).mp g
  have free (k v) : (point E L j).1 ≠ (E k v 0:ℝ) := by
    have e := a (.inr (.inl (k,v)))
    change affineValue (form (axis 0 (E k v 0))) (axis 0 (E k v 0)).c (site E L j) ≠ 0 at e
    rw [axis_eval] at e
    exact sub_ne_zero.mp e
  have off : point E L j ∉ frontier P := by
    intro b
    obtain ⟨i,t,_,e⟩ := (h.edges _).mp b
    have f : affineValue (normal (E i)) (bias (E i)) (xy (point E L j)) = 0 := e ▸ edge_value (E i) t
    exact a (.inl i) f
  have eq : signs E (site E L j) = signs E x := funext (fun k => same E L m (.inl k))
  have u : odd E L j = true ↔ point E L j ∈ interior P := by
    rw [← inp.parity _ off free]
    simp only [odd,decide_eq_true_eq,edgeRay_iff,point]
  rw [u,← signs_iff h inp.proper,← eq,signs_iff h inp.proper]
  change _ ↔ xy (point E L j) ∈ interior (xy '' P)
  rw [← xy.image_interior,xy.injective.mem_set_image]

def diagram (h : Boundary E P) (inp : Presented E P) (he : EdgeHeight E B) :
    Diagram (array E L) (polyXY P) L where
  D := system (rows E L) (start n L)
  sample := site E L
  sample_mem := sample_in _ _
  poly _ := affineCell_convex _ _ _
  face := face_iff _ _
  mat := full_iff _ _ (rows_live E L inp.proper) (regular_xy h ▸ isClosed_closure) _ (odd_iff L h inp)
  lower := by
    intro z hz i x m r
    simp only [array,decide_eq_true_eq]
    exact (compare E L m hz r).1
  upper := by
    intro z hz i x m r
    simp only [array,decide_eq_true_eq]
    exact (compare E L m hz r).2
  H := (2:ℤ)^B
  bounded := by
    intro x hx i
    obtain ⟨y,g,rfl⟩ := interior_subset hx
    simpa using abs_le.mp (polygon_bound h inp.compact he i y g)

end SmallCover.Draft.OverlayProof
