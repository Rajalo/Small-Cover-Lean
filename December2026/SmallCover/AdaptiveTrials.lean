import SmallCover.Resampling
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Adaptive trial bounds from a decreasing integer rank. The distribution
may change after every transition. Survival probabilities are defined by the
finite-prefix recursion; their infinite tail sum is the expected trial count. -/
noncomputable section
open scoped Classical BigOperators Topology

namespace SmallCover.FiniteProbability

variable {State Outcome : Type*} [Fintype Outcome]

def survival (draw : State → Distribution Outcome) (next : State → Outcome → State)
    (rank : State → ℕ) : ℕ → State → ℝ
  | 0, s => if rank s = 0 then 0 else 1
  | t + 1, s => if rank s = 0 then 0 else expect (draw s) (fun o => survival draw next rank t (next s o))

theorem survival_nonneg (draw : State → Distribution Outcome) (next : State → Outcome → State)
    (rank : State → ℕ) (t : ℕ) (s : State) : 0 ≤ survival draw next rank t s := by
  induction t generalizing s with
  | zero => simp only [survival]; split_ifs <;> norm_num
  | succ t ih =>
    simp only [survival]
    split_ifs
    · exact le_rfl
    · exact expect_nonneg _ (fun o => ih (next s o))

/-- Uniform expected decrease is enough; no independence between successive
states is assumed. -/
theorem survival_partial_sum_le (draw : State → Distribution Outcome)
    (next : State → Outcome → State) (rank : State → ℕ)
    (hdrop : ∀ s, 0 < rank s → expect (draw s) (fun o => (rank (next s o) : ℝ)) ≤ rank s - 1 / 2)
    (T : ℕ) (s : State) :
    (∑ t ∈ Finset.range T, survival draw next rank t s) ≤ 2 * rank s := by
  induction T generalizing s with
  | zero => simp
  | succ T ih =>
    by_cases hs : rank s = 0
    · have hz (t : ℕ) : survival draw next rank t s = 0 := by cases t <;> simp [survival, hs]
      simp [hz, hs]
    · rw [Finset.sum_range_succ']
      simp only [survival, if_neg hs]
      rw [← expect_sum]
      have h := expect_mono (draw s) (fun o => ih (next s o))
      rw [expect_const_mul] at h
      have hd := hdrop s (Nat.pos_of_ne_zero hs)
      linarith

theorem adaptive_expected_trials_le (draw : State → Distribution Outcome)
    (next : State → Outcome → State) (rank : State → ℕ)
    (hdrop : ∀ s, 0 < rank s → expect (draw s) (fun o => (rank (next s o) : ℝ)) ≤ rank s - 1 / 2)
    (s : State) :
    Summable (fun t => survival draw next rank t s) ∧
      (∑' t, survival draw next rank t s) ≤ 2 * rank s ∧
      Filter.Tendsto (fun t => survival draw next rank t s) Filter.atTop (𝓝 0) := by
  have hs := summable_of_sum_range_le (fun t => survival_nonneg draw next rank t s)
    (fun T => survival_partial_sum_le draw next rank hdrop T s)
  exact ⟨hs, Real.tsum_le_of_sum_range_le (fun t => survival_nonneg draw next rank t s)
    (fun T => survival_partial_sum_le draw next rank hdrop T s), hs.tendsto_atTop_zero⟩

/-- A successful trial decreases the rank; a rejected trial cannot increase
it. Success probability at least one half gives the required drift. -/
theorem rank_drop_of_progress (draw : State → Distribution Outcome)
    (next : State → Outcome → State) (rank : State → ℕ) (good : State → Outcome → Prop)
    (hmono : ∀ s o, rank (next s o) ≤ rank s)
    (hgood : ∀ s, 0 < rank s → ∀ o, good s o → rank (next s o) + 1 ≤ rank s)
    (hprob : ∀ s, 0 < rank s → 1 / 2 ≤ prob (draw s) (good s)) :
    ∀ s, 0 < rank s → expect (draw s) (fun o => (rank (next s o) : ℝ)) ≤ rank s - 1 / 2 := by
  intro s hs
  have h := expect_mono (draw s) (fun o => show (rank (next s o) : ℝ) ≤
      (rank s : ℝ) - (if good s o then 1 else 0) from by
    by_cases ho : good s o
    · simp only [if_pos ho]
      have hn : (rank (next s o) : ℝ) + 1 ≤ rank s := by exact_mod_cast hgood s hs o ho
      linarith
    · simp only [if_neg ho, sub_zero]
      exact_mod_cast hmono s o)
  rw [expect_sub, expect_const] at h
  have hp := hprob s hs
  change 1 / 2 ≤ expect (draw s) (fun o => if good s o then 1 else 0) at hp
  linarith

end SmallCover.FiniteProbability
