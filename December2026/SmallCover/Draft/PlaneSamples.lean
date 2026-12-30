import SmallCover.Draft.PolygonSigns
import SmallCover.Draft.ArrangementCost

/-! A zero third column turns the rational arrangement enumerator into an enumerator of plane cells. Indices refer only to returned samples. Faces of dimension zero and one are retained. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Lattice
structure Equation where
  a : ℚ
  b : ℚ
  c : ℚ

def form (p : Equation) : XY →L[ℝ] ℝ :=
  (p.a:ℝ) • ContinuousLinearMap.proj 0 + (p.b:ℝ) • ContinuousLinearMap.proj 1

variable {J : Type} [Fintype J] (V : J → Equation) (r : J)
def matrix : Matrix J (Fin 3) ℚ := fun i => ![(V i).a,(V i).b,0]
def rhs (i : J) := (V i).c
abbrev Vec3 := Fin 3 → ℚ
def points := listedArrangementPoints Finset.univ.toList r (matrix V) (rhs V)
abbrev Idx := Fin (points V r).card
def entry (i : Idx V r) : Vec3 :=
  (points V r).toList[i.val]'(by rw [Finset.length_toList]; exact i.isLt)

theorem entry_mem (i : Idx V r) : entry V r i ∈ points V r :=
  Finset.mem_toList.mp (List.getElem_mem _)
theorem entry_all {q} (h : q ∈ points V r) : ∃ i, entry V r i = q := by
  obtain ⟨k,g,b⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr h)
  exact ⟨⟨k,by rwa [Finset.length_toList] at g⟩,b⟩

def sample (i : Idx V r) : XY := ![(entry V r i 0:ℝ),(entry V r i 1:ℝ)]
def label (i : Idx V r) := rationalLabelAt (matrix V) (rhs V) (entry V r i)
def zone (i : Idx V r) := affineCell (form ∘ V) (fun j => (rhs V j:ℝ)) (label V r i)

omit [Fintype J] in
theorem read_value (x : Point3) (j : J) :
    rationalSpatialForms (matrix V) j x =
      form (V j) ![x.1,x.2.1] := by
  simp [rationalSpatialForms,matrix,Fin.sum_univ_succ,form,coordinate3]

theorem sample_in (i : Idx V r) : sample V r i ∈ zone V r i := by
  have h := rationalLabelAt_holds (matrix V) (rhs V) _ (rationalSpatialForms_matrix _) (entry V r i)
  intro j
  simpa only [affineValue,read_value,vectorPoint] using (h j)

theorem zone_cover (x : XY) : ∃ i, x ∈ zone V r i := by
  obtain ⟨w,m,e⟩ := listedArrangementPoints_cover Finset.univ.toList r (by simp)
    (matrix V) (rhs V) (rationalSpatialForms (matrix V))
    (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k) (x 0,x 1,0)
  obtain ⟨i,rfl⟩ := entry_all V r m
  refine ⟨i,fun j => ?_⟩
  have a : ![x 0,x 1] = x := by funext k; fin_cases k <;> rfl
  have u := e j
  simp only [affineValue,read_value,vectorPoint,a] at u
  rw [AffineSign.holds_iff]
  exact u.symm.trans ((AffineSign.holds_iff _ _).mp (sample_in V r i j))

def system : CellSystem XY (Idx V r) where
  region := zone V r
  nonempty i := ⟨_,sample_in V r i⟩
  preconnected _ := affineCell_preconnected _ _ _
  cover := zone_cover V r
  frontier _ _ := affineCell_closure_cellwise _ _ _ _

def leFace (i j : Idx V r) :=
  decide (∀ k, label V r i k = .zero ∨ label V r i k = label V r j k)
theorem face_iff (i j : Idx V r) :
    leFace V r i j = true ↔ zone V r i ⊆ closure (zone V r j) := by
  rw [leFace,decide_eq_true_eq]
  exact (affineCell_subset_closure_iff_signFace _ _ _ _
    (system V r |>.nonempty j) (system V r |>.nonempty i)).symm

theorem sample_count :
    (points V r).card ≤ 4*(2*Fintype.card J+1)^3 := by
  simpa only [Finset.length_toList,Finset.card_univ] using
    listedArrangementPoints_card Finset.univ.toList r (matrix V) (rhs V)
      (rationalSpatialForms (matrix V)) (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k)

end SmallCover.Draft.OverlayProof
