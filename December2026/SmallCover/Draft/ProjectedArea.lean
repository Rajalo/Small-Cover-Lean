import SmallCover.Draft.CrossingRule

/-! If the two projected edge vectors are dependent, every projected point of the triangle lies on an extended edge, including the rank-zero case. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set Grid
theorem flat_projection {a b c d : ℝ} (u v : ℝ) (e : a*d = b*c) :
    (∃ t, u*a+v*c=t*a ∧ u*b+v*d=t*b) ∨
    (∃ t, u*a+v*c=t*c ∧ u*b+v*d=t*d) := by
  by_cases x : a = 0
  · by_cases y : b = 0
    · exact .inr ⟨v,by simp [x],by simp [y]⟩
    left
    have z : c = 0 := (mul_eq_zero.mp (e.symm.trans (by rw [x,zero_mul]))).resolve_left y
    exact ⟨u+v*d/b,by simp [x,z],by field_simp⟩
  left
  refine ⟨u+v*c/a,by field_simp,?_⟩
  field_simp
  nlinarith [congrArg (fun z => v*z) e]

end SmallCover.Draft.Ray
