import SmallCover.Draft.SingleSlice

/-! The strictly positive barycentric part of a triangle is connected and dense in the triangle, including its seams. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
namespace Position

def heart (f : Facet) : Set Space :=
  {x | ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a+b+c = 1 ∧
    a • f.1 + b • f.2.1 + c • f.2.2 = x}

theorem heart_convex (f : Facet) : Convex ℝ (heart f) := by
  rintro _ ⟨a,b,c,ha,hb,hc,e,rfl⟩ _ ⟨x,y,z,hx,hy,hz,g,rfl⟩ u v hu hv k
  have t (r s : ℝ) (p : 0 < r) (q : 0 < s) : 0 < u*r+v*s := by
    rcases hu.eq_or_lt with h|h
    · have := show 0 < v by linarith
      positivity
    positivity
  refine ⟨_,_,_,t _ _ ha hx,t _ _ hb hy,t _ _ hc hz,?_,?_⟩
  · nlinarith only [congrArg (u * ·) e,congrArg (v * ·) g,k]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem heart_inside (f : Facet) : heart f ⊆ panel f := by
  rintro _ ⟨a,b,c,ha,hb,hc,e,rfl⟩
  have t : 0 < a+b := by positivity
  have w := convex_convexHull ℝ (corners f)
  have h : corners f ⊆ panel f := subset_convexHull ℝ _
  have g := w (h (show f.1 ∈ corners f from by simp [corners]))
    (h (show f.2.1 ∈ corners f from by simp [corners]))
    (div_nonneg ha.le t.le) (div_nonneg hb.le t.le) (by rw [← add_div,div_self t.ne'])
  have r := w g (h (show f.2.2 ∈ corners f from by simp [corners])) t.le hc.le e
  simpa only [smul_add,smul_smul,mul_div_cancel₀ _ t.ne'] using r

theorem heart_dense (f : Facet) : IsConnected (heart f) ∧ panel f ⊆ closure (heart f) := by
  let x := (1/3:ℝ) • f.1 + (1/3:ℝ) • f.2.1 + (1/3:ℝ) • f.2.2
  have a : x ∈ heart f := ⟨1/3,1/3,1/3,by norm_num,by norm_num,by norm_num,by norm_num,rfl⟩
  refine ⟨(heart_convex f).isConnected ⟨_,a⟩,convexHull_min ?_ (heart_convex f).closure⟩
  intro y m
  have t : openSegment ℝ y x ⊆ heart f := by
    rintro _ ⟨s,r,hs,hr,e,rfl⟩
    rcases m with rfl|rfl|rfl
    · refine ⟨s+r/3,r/3,r/3,by positivity,by positivity,by positivity,by linarith,?_⟩
      funext i; simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    · refine ⟨r/3,s+r/3,r/3,by positivity,by positivity,by positivity,by linarith,?_⟩
      funext i; simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
    · refine ⟨r/3,r/3,s+r/3,by positivity,by positivity,by positivity,by linarith,?_⟩
      funext i; simp only [x,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring

  apply closure_mono t
  rw [closure_openSegment]
  exact left_mem_segment ℝ _ _
end Position

end SmallCover.Draft.Clip
