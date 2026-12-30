import SmallCover.Draft.RationalWires

/-! Identify the frontier of a compact union with a common interior center by following rays. The set itself need not be convex. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Metric Set
variable {S : Set Space} {p : Space}

theorem exit_ray (hs : IsCompact S) (hp : p ∈ interior S) (u : Space) (hu : ‖u‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ p + r • u ∈ frontier S := by
  let f (r : ℝ) := p + r • u
  have cont : Continuous f := by unfold f; fun_prop
  let T := Ici (0:ℝ) ∩ f ⁻¹' S
  have t0 : (0:ℝ) ∈ T := ⟨mem_Ici.mpr le_rfl, by simpa [f] using (interior_subset hp : p ∈ S)⟩
  have tc : IsClosed T := isClosed_Ici.inter (hs.isClosed.preimage cont)
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall p
  have tb : BddAbove T := by
    refine ⟨R,fun t ht => ?_⟩
    have ht' : 0 ≤ t := ht.1
    have a := mem_closedBall.mp (hR (show f t ∈ S from ht.2))
    simpa [dist_eq_norm,f,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht',hu] using a
  have hm := tc.csSup_mem ⟨0,t0⟩ tb
  have hn : f (sSup T) ∉ interior S := by
    intro bad
    obtain ⟨δ,hδ,g⟩ := Metric.isOpen_iff.mp (isOpen_interior.preimage cont)
      (sSup T) bad
    have hh : sSup T + δ/2 ∈ T := by
      refine ⟨le_trans (show (0:ℝ) ≤ sSup T from hm.1) (by linarith),interior_subset (s:=S) (g (show sSup T + δ/2 ∈ ball (sSup T) δ from ?_))⟩
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    linarith [le_csSup tb hh]
  refine ⟨sSup T,lt_of_le_of_ne hm.1 ?_,subset_closure hm.2,hn⟩
  intro e
  apply hn
  simpa [← e,f] using hp

def rad (p x : Space) := ‖x-p‖⁻¹ • (x-p)
theorem radial_unit {x : Space} (hx : x ≠ p) : ‖rad p x‖ = 1 := by
  rw [rad,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))
theorem rad_ray {r : ℝ} (hr : 0 < r) {u : Space} (hu : ‖u‖ = 1) :
    rad p (p + r • u) = u := by
  rw [rad,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,
    smul_smul,inv_mul_cancel₀ hr.ne',one_smul]

theorem same_ray {x y : Space} (hx : x ≠ p) (hy : y ≠ p) (h : rad p x = rad p y)
    (d : ‖x-p‖ ≤ ‖y-p‖) : x = y ∨ x ∈ openSegment ℝ p y := by
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have e : x-p = (‖x-p‖ / ‖y-p‖) • (y-p) := by
    unfold rad at h
    rw [div_eq_mul_inv,mul_smul,← h,smul_inv_smul₀ a.ne']
  rcases d.eq_or_lt with hd|hd
  · rw [hd,div_self b.ne',one_smul] at e
    exact Or.inl (sub_left_injective e)
  let t := ‖x-p‖ / ‖y-p‖
  have ht : t < 1 := (div_lt_one b).mpr hd
  right
  exact ⟨1-t,t,sub_pos.mpr ht,div_pos a b,by ring,by
    rw [sub_smul,one_smul,sub_add_eq_add_sub,add_sub_assoc,← smul_sub]
    exact (eq_add_of_sub_eq' e).symm⟩

end SmallCover.Draft.Stars
