import SmallCover.Draft.FanCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

def weights (a b c : Space) : Set Space :=
  {x | ∃ i j k : ℝ, 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧ i+j+k=1 ∧ i • a + (j • b + k • c) = x}

variable {a b c x : Space}

theorem hull : convexHull ℝ {a,b,c} = weights a b c := by
  apply Subset.antisymm
  · apply convexHull_min
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨⟨1,0,0,by norm_num,le_rfl,le_rfl,by norm_num,by simp⟩,
        ⟨0,1,0,le_rfl,by norm_num,le_rfl,by norm_num,by simp⟩,
        ⟨0,0,1,le_rfl,le_rfl,by norm_num,by norm_num,by simp⟩⟩
    rintro _ ⟨i,j,k,u,v,w,e,rfl⟩ _ ⟨l,m,n,g,h,r,s,rfl⟩ f t hf ht eq
    refine ⟨f*i+t*l,f*j+t*m,f*k+t*n,by positivity,by positivity,by positivity,?_,?_⟩
    · linear_combination f*e + t*s + eq
    module
  rintro _ ⟨i,j,k,u,v,w,e,rfl⟩
  have sub := subset_convexHull ℝ ({a,b,c} : Set Space)
  have ha := sub (by simp : a ∈ ({a,b,c} : Set Space))
  by_cases g : j+k = 0
  · rw [show i=1 by linarith,show j=0 by linarith,show k=0 by linarith]
    simpa using ha
  have p : 0 < j+k := lt_of_le_of_ne (by positivity) (Ne.symm g)
  have cv := convex_convexHull ℝ ({a,b,c} : Set Space)
  have aux := cv (sub (by simp : b ∈ ({a,b,c} : Set Space)))
    (sub (by simp : c ∈ ({a,b,c} : Set Space)))
    (div_nonneg v p.le) (div_nonneg w p.le) (by rw [← add_div,div_self g])
  simpa only [smul_add,smul_smul,mul_div_cancel₀ _ g] using cv ha aux u p.le (by linarith)

theorem split_hull (h : x ∈ convexHull ℝ {a,b,c}) :
    ∃ y ∈ segment ℝ b c, x ∈ segment ℝ a y := by
  rw [hull] at h
  obtain ⟨i,j,k,u,v,w,e,rfl⟩ := h
  by_cases g : j+k = 0
  · rw [show i=1 by linarith,show j=0 by linarith,show k=0 by linarith]
    exact ⟨b,left_mem_segment _ _ _,by simpa using left_mem_segment ℝ a b⟩
  have p : 0 < j+k := lt_of_le_of_ne (by positivity) (Ne.symm g)
  refine ⟨_,⟨j/(j+k),k/(j+k),div_nonneg v p.le,div_nonneg w p.le,
    by rw [← add_div,div_self g],rfl⟩,i,j+k,u,p.le,by linarith,?_⟩
  rw [smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ g,mul_div_cancel₀ _ g]

abbrev Sample := Fin 3 → ℚ
def pt (q : Sample) : Space := fun j => (q j:ℝ)
theorem pt_inj : Function.Injective pt := by
  intro p q h
  funext i
  exact_mod_cast (show (p i:ℝ) = q i from congrFun h i)
theorem face_hull (p : Triple) : faceSet p = convexHull ℝ {pt (p 0),pt (p 1),pt (p 2)} := by
  rw [hull]
  have e (x : Space) (i : Fin 3) : coordinate3 i (vectorPoint x) = x i := by
    fin_cases i <;> rfl
  ext x
  constructor
  · rintro ⟨u,v,hu,hv,s,m⟩
    refine ⟨1-u-v,u,v,by linarith,hu,hv,by ring,?_⟩
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pt]
    have g := m i
    rw [e] at g
    linarith
  rintro ⟨i,j,k,u,v,w,l,rfl⟩
  refine ⟨j,k,v,w,by linarith,fun d => ?_⟩
  rw [e]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,pt]
  linear_combination (p 0 d:ℝ)*l

theorem face_closed (p : Triple) : IsClosed (faceSet p) :=
  (Ray.face_closed p).preimage charts.continuous

end SmallCover.Draft.Stars.Fans

