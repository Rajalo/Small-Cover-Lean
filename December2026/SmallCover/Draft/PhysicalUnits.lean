import SmallCover.Draft.Windows

/-! A uniform change of length unit and origin for real benchmark jobs and decoded jobs, in arbitrary dimension. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid
variable {d q : ℕ} {a : Pt d} {P A : Set (Pt d)} {l δ : ℝ}

def zoom (a : Pt d) (h : 0 < q) : Pt d ≃ₜ Pt d where
  toFun x i := q * (x i - a i)
  invFun x i := x i / q + a i
  left_inv x := by
    funext i
    simp [mul_div_cancel_left₀ _ (show (q:ℝ) ≠ 0 by positivity)]
  right_inv x := by
    funext i
    simp [mul_div_cancel₀ _ (show (q:ℝ) ≠ 0 by positivity)]
  continuous_toFun := by apply continuous_pi; intro i; fun_prop
  continuous_invFun := by apply continuous_pi; intro i; fun_prop

theorem zoom_box (hq : 0 < q) {x u : Pt d} (h : x ∈ box u 1) :
    zoom a hq x ∈ box (zoom a hq u) q := by
  intro i
  change (q:ℝ)*(u i - a i) ≤ q*(x i - a i) ∧
    (q:ℝ)*(x i - a i) ≤ q*(u i - a i)+q
  have m := Nat.cast_nonneg (α:=ℝ) q
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right (h i).1 _) m,by
    linarith [mul_le_mul_of_nonneg_left (h i).2 m]⟩

theorem unzoom_box (hq : 0 < q) (b : 1 ≤ δ*q) {x u : Pt d}
    (h : x ∈ box u ((q:ℝ)+1)) :
    (zoom a hq).symm x ∈ box ((zoom a hq).symm u) (1+δ) := by
  intro i
  have m : (0:ℝ) < q := by positivity
  change u i / q + a i ≤ x i / q + a i ∧ x i / q + a i ≤ u i / q + a i + (1+δ)
  refine ⟨add_le_add_right (div_le_div_of_nonneg_right (h i).1 m.le) _,?_⟩
  have t : (x i - u i)/q ≤ 1+δ := (div_le_iff₀ m).mpr (by linarith [(h i).2])
  rw [sub_div] at t
  linarith

theorem map_good {f : Pt d ≃ₜ Pt d} {r : ℝ} (h : Good P l A)
    (g : ∀ u x, x ∈ box u l → f x ∈ box (f u) r) :
    Good (f '' P) r (f '' A) := by
  obtain ⟨u,U,op,co,sub,bx,rfl⟩ := h
  refine ⟨f u,f '' U,f.isOpenMap U op,co.image _ f.continuous.continuousOn,?_,?_,f.image_closure U⟩
  · rw [← f.image_interior]
    exact image_mono sub
  rintro _ ⟨x,hx,rfl⟩
  exact g _ _ (bx hx)

theorem zoom_good (a : Pt d) (hq : 0 < q) (h : Good P 1 A) :
    Good (zoom a hq '' P) q (zoom a hq '' A) :=
  map_good h (fun _ _ g => zoom_box hq g)

theorem unzoom_good (a : Pt d) (hq : 0 < q) (b : 1 ≤ δ*q)
    (h : Good (zoom a hq '' P) ((q:ℝ)+1) A) :
    Good P (1+δ) ((zoom a hq).symm '' A) := by
  have g := map_good (f:=(zoom a hq).symm) h (fun _ _ v => unzoom_box hq b v)
  simpa only [image_image,Homeomorph.symm_apply_apply,image_id'] using g

theorem good_closed (h : Good P l A) : IsClosed A := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := h
  exact isClosed_closure

theorem good_inside (h : Good P l A) (cl : IsClosed P) : A ⊆ P := by
  obtain ⟨_,_,_,_,s,_,rfl⟩ := h
  exact closure_minimal (s.trans interior_subset) cl

theorem good_box (h : Good P l A) : ∃ u, A ⊆ box u l := by
  obtain ⟨u,_,_,_,_,s,rfl⟩ := h
  exact ⟨u,closure_minimal s (box_closed _ _)⟩

end SmallCover.Draft.Scheme
