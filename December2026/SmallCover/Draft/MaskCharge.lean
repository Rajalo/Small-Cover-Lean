import SmallCover.Draft.AxisOverlay
import SmallCover.Draft.PaidMarks

/-! Cost of turning the polygon subdivision into the mask and witness tables. The implementation may recompute reachability for every bit. It never enumerates all masks or all tuples. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset Exchange Ray
namespace DistrictData
variable {t m N q : ℕ} (A : DistrictData t m)

theorem start_count : A.starts.card ≤ m*t :=
  (card_le_univ _).trans (by simp [Site])
theorem mask_count : A.masks.card ≤ m*t := card_image_le.trans (start_count A)
theorem tuple_count : A.tuples.card ≤ t :=
  card_image_le.trans ((card_filter_le _ _).trans (by simp))
def reachWork (A : DistrictData t m) :=
  ∑ s ∈ A.starts, ∑ _i ∈ Finset.univ (α:=Fin t),
    reachRelationChecks (CellFlags.edge A.face (A.alive s.1)) s.2

theorem reach_work : A.reachWork ≤ m*t*(t*(2*t^3)) := by
  have e (s : Site t m) :
      (∑ _i ∈ Finset.univ (α:=Fin t),
        reachRelationChecks (CellFlags.edge A.face (A.alive s.1)) s.2) ≤ t*(2*t^3) := by
    have h := reachRelationChecks_le (CellFlags.edge A.face (A.alive s.1)) s.2
    simp only [Fintype.card_fin] at h
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using Nat.mul_le_mul_left t h
  apply (sum_le_sum (s:=A.starts) (fun s _ => e s)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (start_count A)

def compares (t m u v : ℕ) :=
  (t+1)^2*(m+1)+u^2*(t+1)+t*v*(t+1)+t^2*(v+1)^2*(t+1)
def databaseWork (A : DistrictData t m) (N q : ℕ) :=
  let c := t+m+N+2*q+1
  bitCharge (c+64) (128*c^3*(1+A.reachWork+compares t m A.starts.card A.masks.card))
def databaseBound (t m N q : ℕ) :=
  let c := t+m+N+2*q+1
  bitCharge (c+64) (128*c^3*(1+m*t*(t*(2*t^3))+compares t m (m*t) (m*t)))

theorem database_cost {u : ℕ} (h : t ≤ u) (N q : ℕ) :
    A.databaseWork N q ≤ databaseBound u m N q := by
  have a := (start_count A).trans (Nat.mul_le_mul_left m h)
  have b := (mask_count A).trans (Nat.mul_le_mul_left m h)
  have c : A.reachWork ≤ m*u*(u*(2*u^3)) := (reach_work A).trans (by gcongr)
  unfold databaseWork databaseBound compares
  apply bitCharge_mono
  · omega
  gcongr

variable {A} {P : Set XY} (G : A.Geometry P N q)
theorem database_encoding [Fintype (Job P N q)] :
    Function.Injective (code G) ∧
    Finset.univ.image (code G) = A.masks ∧
    (fun s => Finset.image (code G) s) '' rows P (district N) q = (↑A.tuples : Set _) ∧
    Fintype.card (Job P N q) ≤ m*t ∧ (rows P (district N) q).ncard ≤ t := by
  refine ⟨code_injective G,mask_table G,tuple_table G,?_,?_⟩
  · have h := mask_count A
    rwa [← mask_table G,card_image_of_injective _ (code_injective G),card_univ] at h
  have inj : Function.Injective (fun s => Finset.image (code G) s) := by
    intro a b e
    exact (Finset.image_injective (code_injective G)) e
  have h : (↑A.tuples : Set (Finset (Mask t))).ncard ≤ t := by simpa using tuple_count A
  rw [← tuple_table G,Set.ncard_image_of_injective _ inj] at h
  exact h
end DistrictData

end SmallCover.Draft.Grid
