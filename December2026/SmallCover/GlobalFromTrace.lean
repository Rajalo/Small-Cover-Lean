import SmallCover.DerivedNetOracle
import SmallCover.Localization

/-! Global cover bounds with a proved net theorem. No epsilon-net oracle is
assumed. Candidate completeness, geometric trace counts and localization data
remain explicit hypotheses. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover

theorem global_cover_from_trace
    {Cell Point Candidate : Type*} [Fintype Cell] [Fintype Candidate]
    [DecidableEq Candidate] [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (localDemand : Cell → Set Point)
    (C n K b opt rate : ℕ) (k : Cell → ℕ)
    (hC : 0 < C) (hk : ∀ d, 0 < k d) (hK : ∀ d, k d ≤ K)
    (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Cell → Finset Candidate) (hcover : ∀ d, Covers hit (localDemand d) (O d))
    (hsize : ∀ d, (O d).card ≤ k d)
    (hregions : ∀ x ∈ demand, ∃ d, x ∈ localDemand d)
    (hcharge : (∑ d, k d) ≤ rate * opt)
    (htrace : ∀ d, CubicTraceBound hit (localDemand d) C n) :
    ∃ S : Finset Candidate, Covers hit demand S ∧
      (S.card : ℝ) ≤ (257 * (rate : ℝ)) * netLog C n K * opt := by
  have hlocal (d : Cell) : ∃ S : Finset Candidate,
      S.card ≤ netSize C n (k d) ∧ Covers hit (localDemand d) S :=
    cover_exists_of_cubic_trace hit (localDemand d) C n (k d) b
      hC (hk d) hb hM (htrace d) (O d) (hcover d) (hsize d)
  let S : Cell → Finset Candidate := fun d => Classical.choose (hlocal d)
  have hsmall (d : Cell) : ((S d).card : ℝ) ≤ 257 * (k d : ℝ) * netLog C n K := by
    have hnat := (Classical.choose_spec (hlocal d)).1
    have hcast : ((S d).card : ℝ) ≤ netSize C n (k d) := by exact_mod_cast hnat
    exact hcast.trans (netSize_le_linear_log C n (k d) K (hk d) (hK d))
  have hcovered (d : Cell) : Covers hit (localDemand d) (S d) :=
    (Classical.choose_spec (hlocal d)).2
  refine ⟨unionCover S, unionCover_covers hit demand localDemand S hregions hcovered, ?_⟩
  have hcard : ((unionCover S).card : ℝ) ≤ ∑ d, ((S d).card : ℝ) :=
    by exact_mod_cast unionCover_card_le S
  have hchargeR : (∑ d, (k d : ℝ)) ≤ rate * opt := by exact_mod_cast hcharge
  calc
    ((unionCover S).card : ℝ) ≤ ∑ d, ((S d).card : ℝ) := hcard
    _ ≤ ∑ d, 257 * (k d : ℝ) * netLog C n K := Finset.sum_le_sum fun d _ => hsmall d
    _ = (257 * netLog C n K) * (∑ d, (k d : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ (257 * netLog C n K) * (rate * opt) :=
      mul_le_mul_of_nonneg_left hchargeR (by have h := netLog_lower C n K; positivity)
    _ = (257 * (rate : ℝ)) * netLog C n K * opt := by ring

theorem global_logarithmic_cover_from_trace
    {Cell Point Candidate : Type*} [Fintype Cell] [Fintype Candidate]
    [DecidableEq Candidate] [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (localDemand : Cell → Set Point)
    (C n b opt : ℕ) (k : Cell → ℕ)
    (hC : 0 < C) (hk : ∀ d, 0 < k d) (hK : ∀ d, k d ≤ (n + 7) ^ 3)
    (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Cell → Finset Candidate) (hcover : ∀ d, Covers hit (localDemand d) (O d))
    (hsize : ∀ d, (O d).card ≤ k d)
    (hregions : ∀ x ∈ demand, ∃ d, x ∈ localDemand d)
    (hcharge : (∑ d, k d) ≤ 27 * opt)
    (htrace : ∀ d, CubicTraceBound hit (localDemand d) C n) :
    ∃ S : Finset Candidate, Covers hit demand S ∧
      (S.card : ℝ) ≤ 6939 *
        (Real.log ((C : ℝ) + 1) + 4 * Real.log ((n : ℝ) + 2) + 14) * opt := by
  obtain ⟨S, hs, hcard⟩ := global_cover_from_trace hit demand localDemand C n ((n + 7) ^ 3)
    b opt 27 k hC hk hK hb hM O hcover hsize hregions hcharge htrace
  norm_num only [Nat.cast_ofNat, Nat.reduceMul, show (257 : ℝ)*27 = 6939 by norm_num] at hcard
  refine ⟨S, hs, hcard.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg opt)
  exact mul_le_mul_of_nonneg_left (polynomial_budget_log C n) (by norm_num)

end SmallCover
