import SmallCover.RandomizedSearch
import SmallCover.CountedSampling
import Mathlib.Analysis.SpecificLimits.Normed

/-! Lemma 7 at the actual candidate count. A cap reached by a live state certifies infeasibility of the guess. The trial bound includes all restarts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Trials
set_option maxHeartbeats 2200000

open FiniteProbability
open scoped Topology
variable {X C : Type*} [Fintype C] [Nonempty C]

def rounds (C : Type*) [Fintype C] := Nat.clog 2 (2 * Fintype.card C)
theorem update_certificate (hit : C → X → Prop) (D : Set X)
    {a n k : ℕ} (ha : 0 < a) (hk : 0 < k) (trace : CubicTraceBound hit D a n)
    (v : SampleVerifier hit D (netSize a n k)) :
    let s := netSize a n k
    let rank := @samplingRank X C _ (8*k*rounds C) hit D k s
    let tail := fun t => survival samplingDraw (samplingNext hit D k s v)
      rank t (initialSamplingState hit D k s)
    (∑' t, tail t) ≤ 16 * k * Nat.clog 2 (2*Fintype.card C) ∧
    Filter.Tendsto tail Filter.atTop (𝓝 0) ∧
    ∀ state, rank state = 0 →
      (∃ result : CoverResult hit D s, state = .inl result) ∨
      (∀ O : Finset C, Covers hit D O → k < O.card) := by
  dsimp only
  obtain ⟨exp,lim⟩ := randomized_search_expected_trials hit D a n k (rounds C) ha hk trace v
  refine ⟨exp,lim,?_⟩
  intro state hs
  by_cases can : ∃ O : Finset C, Covers hit D O ∧ O.card ≤ k
  · obtain ⟨O,cov,sz⟩ := can
    have hp := Fintype.card_pos (α:=C)
    have hb : 0 < rounds C := Nat.clog_pos (by decide) (by omega)
    have le : Fintype.card C ≤ 2^rounds C :=
      (by omega : Fintype.card C ≤ 2*Fintype.card C).trans (Nat.le_pow_clog (by decide) _)
    exact .inl (samplingRank_zero_is_cover hit D k _ _ hk hb le O cov sz state hs)
  · exact .inr (fun O h => lt_of_not_ge fun g => can ⟨O,h,g⟩)

def reject (N : ℕ) : ℝ := 1 - (N:ℝ) / (2:ℝ)^(Nat.clog 2 N)
theorem fair_ticket {N : ℕ} (hn : 0 < N) :
    0 ≤ reject N ∧ reject N < 1/2 ∧
    (∑' t : ℕ, reject N ^ t) < 2 ∧
    (∑' t : ℕ, reject N ^ t * (1 / (2:ℝ)^Nat.clog 2 N)) = 1 / (N:ℝ) := by
  obtain ⟨l,u⟩ := ticket_power_bounds N hn
  have hl : (N:ℝ) ≤ 2 ^ Nat.clog 2 N := by exact_mod_cast l
  have hu : (2:ℝ)^Nat.clog 2 N < 2*N := by exact_mod_cast u
  have h₁ : 0 ≤ reject N := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hl)
  have h₂ : reject N < 1/2 := by
    unfold reject
    have h : 1/2 < (N:ℝ)/2^Nat.clog 2 N := (lt_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have eq := tsum_geometric_of_lt_one h₁ (by linarith : reject N < 1)
  refine ⟨h₁,h₂,?_,?_⟩
  · rw [eq, inv_eq_one_div,div_lt_iff₀ (by linarith)]
    linarith
  · rw [tsum_mul_right,eq]
    unfold reject
    rw [sub_sub_cancel]
    field_simp
    ring

end SmallCover.Draft.Trials
