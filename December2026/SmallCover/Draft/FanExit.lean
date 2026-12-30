import SmallCover.Draft.FanCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

def ray (a x : Space) (t : ℝ) := (1-t) • a + t • x
theorem ray_cont (a x : Space) : Continuous (ray a x) := by unfold ray;fun_prop

theorem stays [Finite J] (u : key D x = key D a) :
    IsOpen ((ray a x) ⁻¹' (cell D a)) := by
  let C := fun i => {t | (key D a i).holds (val D (ray a x t) i)}
  suffices IsOpen (⋂ i, C i) by
    rwa [show ray a x ⁻¹' cell D a = ⋂ i, C i by ext t; simp only [mem_preimage,cell,affineCell,C,mem_iInter,mem_setOf_eq,val]]
  apply isOpen_iInter_of_finite
  intro i
  have hv : Continuous (fun t => val D (ray a x t) i) :=
    ((D.f i).continuous.comp (ray_cont a x)).add continuous_const
  unfold C
  cases e : key D a i with
  | negative => exact isOpen_lt hv continuous_const
  | positive => exact isOpen_lt continuous_const hv
  | zero =>
    have m : val D a i = 0 := (AffineSign.holds_iff .zero _).mpr e
    have n : val D x i = 0 := (AffineSign.holds_iff .zero _).mpr ((congrFun u i).trans e)
    have k (t) : val D (ray a x t) i = 0 := by
      unfold val affineValue at m n ⊢
      simp only [ray,map_add,map_smul,smul_eq_mul];linear_combination (1-t)*m+t*n
    simp [AffineSign.holds,k]

theorem exit [Finite J] (u : key D x = key D a) (ne : x ≠ a)
    (bd : Bornology.IsBounded (closure (cell D a))) :
    ∃ b, drop D a b ∧ x ∈ openSegment ℝ a b := by
  have reach : ∃ t : ℝ, 1 < t ∧ drop D a (ray a x t) := by
    by_contra! hn
    let W := Iic (1:ℝ) ∪ ray a x ⁻¹' closure (cell D a)
    have eq : W = Iio (1:ℝ) ∪ ray a x ⁻¹' cell D a := by
      ext t
      constructor
      · intro h
        rcases lt_trichotomy t 1 with a'|rfl|gt
        · exact Or.inl a'
        · exact Or.inr (by simpa [ray] using (inside.mpr u : x ∈ cell D a))
        have down' := closer.mp (h.resolve_left (not_le.mpr gt))
        exact Or.inr (inside.mpr (by_contradiction fun h => hn t gt ⟨down',Ne.symm h⟩))
      exact fun h => h.elim (fun lt => Or.inl (mem_Iic.mpr (le_of_lt (mem_Iio.mp lt)))) (fun m => Or.inr (mem_preimage.mpr (subset_closure (mem_preimage.mp m))))
    have hcl : IsClopen W :=
      ⟨isClosed_Iic.union (isClosed_closure.preimage (ray_cont a x)),
        by rw [eq]; exact isOpen_Iio.union (stays u)⟩
    obtain ⟨r,g⟩ := Metric.isBounded_iff.mp bd
    have ra := subset_closure (here D a)
    have rn : 0 ≤ r := (dist_self a).symm.le.trans (g ra ra)
    have dp := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
    let t := r / ‖x-a‖ + 2
    have gt : 1 < t := by unfold t;linarith [div_nonneg rn dp.le]
    have v : t ∈ W := by rw [hcl.eq_univ ⟨1,Or.inl (mem_Iic.mpr le_rfl)⟩];trivial
    have w : dist (ray a x t) a ≤ r := g (v.resolve_left (not_le.mpr gt)) ra
    rw [dist_eq_norm,show ray a x t - a = t • (x-a) by unfold ray;module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < t)] at w
    change (r / ‖x-a‖ + 2) * _ ≤ _ at w
    rw [add_mul,div_mul_cancel₀ _ dp.ne'] at w
    linarith
  obtain ⟨t,gt,m⟩ := reach
  have tp : 0 < t := by linarith
  refine ⟨_,m,1-t⁻¹,t⁻¹,sub_pos.mpr (inv_lt_one_of_one_lt₀ gt),inv_pos.mpr tp,by ring,?_⟩
  ext j
  simp only [ray,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp;ring

theorem bounded {P : Set Space} (h : marked D P) (cp : IsCompact P) (m : a ∈ P) :
    Bornology.IsBounded (closure (cell D a)) :=
  cp.isBounded.subset (fun _ g => h.descend cp.isClosed m (closer.mp g))

end SmallCover.Draft.Stars.Fans

