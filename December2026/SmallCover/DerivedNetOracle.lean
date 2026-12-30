import SmallCover.EpsilonNets
import SmallCover.NetSize
import SmallCover.Algorithm

/-! Derive the net oracle formerly assumed by the reweighting theorem.
The remaining geometric input is an explicit cubic coverage-pattern bound. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover
open FiniteProbability

variable {Point Candidate : Type*} [Fintype Candidate]

def CubicTraceBound (hit : Candidate → Point → Prop) (demand : Set Point)
    (C n : ℕ) : Prop :=
  ∀ s : ℕ, ∀ samples : (Fin s → Candidate) × (Fin s → Candidate),
    (traceFamily hit demand (pooled samples)).card ≤ C * (n + 2 * s + 1) ^ 3

theorem weighted_net_failure_le_half (p : Distribution Candidate)
    (hit : Candidate → Point → Prop) (demand : Set Point) (C n k : ℕ)
    (hC : 0 < C) (hk : 0 < k) (htrace : CubicTraceBound hit demand C n) :
    prob (iid p (Fin (netSize C n k))) (BadSample p hit demand (1 / (2 * (k : ℝ)))) ≤
      1 / 2 := by
  let s := netSize C n k
  have hsize : 4 ≤ (1 / (2 * (k : ℝ))) * Fintype.card (Fin s) := by
    simpa only [Fintype.card_fin, s] using netSize_ghost_large C n k hk
  have hp := epsilon_net_failure_bound (I := Fin s) p hit demand (1 / (2 * (k : ℝ)))
    (C * (n + 2 * s + 1) ^ 3) hsize (htrace s)
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have he : -(1 / (2 * (k : ℝ))) * s / 8 = -(s : ℝ) / (16 * k) := by
    field_simp [hkR.ne']
    ring_nf
    simp
  norm_num only [Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_add,
    Nat.cast_one, Nat.cast_ofNat] at hp
  rw [he] at hp
  have ht := cubic_tail_le_half C n k s hC hk (netSize_lower C n k)
  exact hp.trans (by simpa only [mul_assoc] using ht)

def doublingDistribution [Nonempty Candidate] (c : Candidate → ℕ) : Distribution Candidate where
  mass f := weight c f / SmallCover.mass c
  nonneg f := div_nonneg (weight_pos c f).le (mass_pos c).le
  total := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change SmallCover.mass c * (SmallCover.mass c)⁻¹ = 1
    exact mul_inv_cancel₀ (mass_pos c).ne'

theorem doubling_range_probability [Nonempty Candidate] (c : Candidate → ℕ)
    (hit : Candidate → Point → Prop) (x : Point) :
    prob (doublingDistribution c) (fun f => hit f x) = hitMass hit c x / SmallCover.mass c := by
  unfold prob expect doublingDistribution hitMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro f hf
  by_cases h : hit f x <;> simp [h]

/-- No net-existence hypothesis remains: weighted epsilon-net existence is
derived from the cubic trace bound and the proved sampling inequality. -/
theorem net_exists_of_cubic_trace [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (C n k : ℕ)
    (hC : 0 < C) (hk : 0 < k) (htrace : CubicTraceBound hit demand C n)
    (c : Candidate → ℕ) :
    ∃ S : Finset Candidate, S.card ≤ netSize C n k ∧ IsNet hit demand k c S := by
  let p := doublingDistribution c
  have hp := weighted_net_failure_le_half p hit demand C n k hC hk htrace
  have hp' : prob (iid p (Fin (netSize C n k)))
      (BadSample p hit demand (1 / (2 * (k : ℝ)))) < 1 := by linarith
  obtain ⟨sample, hs⟩ := exists_not_of_prob_lt_one _ _ hp'
  refine ⟨Finset.univ.image sample, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := sample))
  · intro x hx hh
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    have hden : 0 < 2 * (k : ℝ) := by positivity
    have hheavy : 1 / (2 * (k : ℝ)) ≤ prob p (fun f => hit f x) := by
      rw [doubling_range_probability]
      apply (div_le_div_iff₀ hden (mass_pos c)).mpr
      nlinarith [hh]
    have hcovered : ∃ i, hit (sample i) x := by
      by_contra hn
      push_neg at hn
      exact hs ⟨x, hx, hheavy, hn⟩
    obtain ⟨i, hi⟩ := hcovered
    exact ⟨sample i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩

theorem cover_exists_of_cubic_trace [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (C n k b : ℕ)
    (hC : 0 < C) (hk : 0 < k) (hb : 0 < b)
    (hM : Fintype.card Candidate ≤ 2 ^ b)
    (htrace : CubicTraceBound hit demand C n)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k) :
    ∃ S : Finset Candidate, S.card ≤ netSize C n k ∧ Covers hit demand S :=
  cover_exists_of_net_oracle hit demand k b (netSize C n k) hk hb hM O hcover hsize
    (net_exists_of_cubic_trace hit demand C n k hC hk htrace)

theorem search_succeeds_of_cubic_trace [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (C n k b : ℕ)
    (hC : 0 < C) (hk : 0 < k) (hb : 0 < b)
    (hM : Fintype.card Candidate ≤ 2 ^ b)
    (htrace : CubicTraceBound hit demand C n)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k) :
    ∃ result : CoverResult hit demand (netSize C n k),
      verifiedSearch hit demand k (netSize C n k)
        (stepFromNet hit demand k (netSize C n k)
          (net_exists_of_cubic_trace hit demand C n k hC hk htrace))
        (8 * k * b) (fun _ => 0) = some result :=
  verifiedSearch_succeeds hit demand k b (netSize C n k) hk hb hM O hcover hsize _

end SmallCover
