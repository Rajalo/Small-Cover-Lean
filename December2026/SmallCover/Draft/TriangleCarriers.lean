import SmallCover.Draft.CarrierCells
import SmallCover.Draft.MeshShift

/-! Integer supporting planes from rational triangular facets. A single carrier per triangle handles the entire regular solid, including cells of lower dimension. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open Set Grid
variable {n : ℕ}
def faceNormal (F : Frame) : Vec :=
  ![minor2 F.a F.b 1 2,minor2 F.a F.b 2 0,minor2 F.a F.b 0 1]
def planeRows (M : Fin n → Triple) : Matrix (Fin n) (Fin 3) ℤ :=
  fun i j => (tripleFrame (M i)).h * faceNormal (tripleFrame (M i)) j
def planeBias (M : Fin n → Triple) : Fin n → ℤ :=
  fun i => -dotZ (faceNormal (tripleFrame (M i))) (tripleFrame (M i)).base

def facePoint (p : Triple) (x : Point3) :=
  ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ ∀ j, coordinate3 j x =
    (p 0 j:ℝ)+u*((p 1 j:ℝ)-p 0 j)+v*((p 2 j:ℝ)-p 0 j)
structure Triangulated (M : Fin n → Triple) (P : Set Point3) : Prop where
  regular : closure (interior P) = P
  proper : ∀ i, ∃ j, faceNormal (tripleFrame (M i)) j ≠ 0
  mesh : ∀ x, x ∈ frontier P ↔ ∃ i, facePoint (M i) x

theorem normal_orth (F : Frame) :
    dotZ (faceNormal F) F.a = 0 ∧ dotZ (faceNormal F) F.b = 0 := by
  simp [dotZ,faceNormal,minor2,Fin.sum_univ_succ]
  constructor <;> ring

variable {M : Fin n → Triple} {P : Set Point3}

theorem plane_value {i : Fin n} {x : Point3} (hit : facePoint (M i) x) :
    affineValue (integerSpatialForms (planeRows M) i) (planeBias M i) x = 0 := by
  obtain ⟨u,v,_,_,_,e⟩ := hit
  let F := tripleFrame (M i)
  let m := faceNormal F
  have w (j) : (planeRows M i j:ℝ) * coordinate3 j x =
      (m j:ℝ)*(F.base j + u*F.a j + v*F.b j) := by
    change ((F.h*m j:ℤ):ℝ)*_ = _
    rw [Int.cast_mul,e,mul_comm (F.h:ℝ),mul_assoc,triple_equation]
  have calcDot (a : Vec) :
      (∑ j, (m j:ℝ) * (a j:ℝ)) = (dotZ m a:ℝ) := by simp [dotZ]
  have z : ∑ j, (planeRows M i j:ℝ)*coordinate3 j x = (dotZ m F.base:ℝ) := by
    simp only [w,mul_add,← mul_assoc,Finset.sum_add_distrib]
    have eq (a : Vec) (t : ℝ) :
        (∑ j, (m j:ℝ)*t*a j) = t*(dotZ m a:ℝ) := by
      rw [← calcDot,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [eq,eq,calcDot]
    simp [m,(normal_orth F).1,(normal_orth F).2]
  simp only [affineValue,integerSpatialForms,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,z,planeBias,Int.cast_neg]
  simp [F,m]

theorem Triangulated.cellwise (T : Triangulated M P) :
    Cellwise (affineCell (integerSpatialForms (planeRows M)) (fun i => (planeBias M i:ℝ))) P := by
  apply carrier_cells _ _ T.regular
  · intro i
    obtain ⟨j,hj⟩ := T.proper i
    refine ⟨spatialBasis j,?_⟩
    change spatialMatrix (integerSpatialForms (planeRows M)) i j ≠ 0
    rw [integerSpatialForms_matrix]
    change (planeRows M i j:ℝ) ≠ 0
    exact_mod_cast (show planeRows M i j ≠ 0 from mul_ne_zero (tripleFrame _).pos.ne' hj)
  intro x hx
  obtain ⟨i,g⟩ := (T.mesh x).mp hx
  exact ⟨i,plane_value g⟩

end SmallCover.Draft.Events
