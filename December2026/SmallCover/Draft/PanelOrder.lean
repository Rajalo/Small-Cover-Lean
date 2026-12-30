import SmallCover.Draft.GapTime
import SmallCover.Draft.PanelSection

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Transfer
open Scheme

/-- The comparison at the end of Section 4. The two factors are
the actual threshold of Theorem 8 and count factor of Theorem 13. -/
theorem optimal_order {ε : ℝ} (p : 0 < ε) (e : ε ≤ 1/16) :
    1/(2048*ε^3) ≤ threshold (countAxis ε ^ 3) ∧
    threshold (countAxis ε ^ 3) ≤ ((density ε : ℝ)+1)^3 ∧
    ((density ε : ℝ)+1)^3 ≤ 2/ε^3 := by
  let k := countAxis ε ^ 3
  have g : 4 ≤ k := (valid_colors p e).2.2.2.trans_eq (valid_colors p e).2.2.1
  have z : (4:ℝ) ≤ k := by exact_mod_cast g
  have y : (0:ℝ) < k := by linarith
  have a : (1/(8*ε))^3 ≤ (k:ℝ) := by
    unfold k countAxis
    push_cast
    exact pow_le_pow_left₀ (by positivity) (Nat.lt_floor_add_one _).le 3
  have m : (k:ℝ) ≤ ((density ε : ℝ)+1)^3 := by
    unfold k countAxis density
    push_cast
    have t : 1/(8*ε) ≤ 1/ε := one_div_le_one_div_of_le p (by linarith)
    exact pow_le_pow_left₀ (by positivity)
      (add_le_add_right ((Nat.floor_le (by positivity)).trans (t.trans (Nat.le_ceil _))) 1) 3
  have lo : 1/(2048*ε^3) = (1/(8*ε))^3/4 := by ring
  have sm : 1/(2*(k:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)];linarith
  have hi : (density ε : ℝ)+1 ≤ (9/8)/ε := by
    have w := (lt_div_iff₀ p).mp
      (show (density ε : ℝ)-1 < 1/ε by
        unfold density
        linarith [Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/ε)])
    rw [le_div_iff₀ p]
    linarith
  refine ⟨?_,?_,(pow_le_pow_left₀ (by positivity) hi 3).trans ?_⟩
  · rw [lo]
    change _ ≤ (k:ℝ)/2-1+1/(2*k)
    linarith [show (0:ℝ) < 1/(2*k) by positivity]
  · change (k:ℝ)/2-1+1/(2*k) ≤ _
    linarith
  rw [div_pow]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

end SmallCover.Draft.Stars.Transfer
