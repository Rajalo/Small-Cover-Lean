import SmallCover.DerivedNetOracle

/-! Statistical guarantees for the actual verified rejection rule.
These are independent of the cost of the geometric verifier and sampler. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover
open FiniteProbability

variable {Point Candidate : Type*} [Fintype Candidate] [Nonempty Candidate]

abbrev SampleVerifier (hit : Candidate → Point → Prop) (demand : Set Point) (s : ℕ) :=
  (sample : Fin s → Candidate) →
    Sum {_u : Unit // ∀ x ∈ demand, ∃ i, hit (sample i) x}
      {x : Point // x ∈ demand ∧ SampleMiss hit sample x}

def TrialProgress (hit : Candidate → Point → Prop) (demand : Set Point)
    (k s : ℕ) (c : Candidate → ℕ) (verify : SampleVerifier hit demand s)
    (sample : Fin s → Candidate) : Prop :=
  match verify sample with
  | Sum.inl _ => True
  | Sum.inr x => (2 * (k : ℝ)) * hitMass hit c x.val ≤ SmallCover.mass c

theorem rejected_sample_is_bad (hit : Candidate → Point → Prop) (demand : Set Point)
    (k s : ℕ) (hk : 0 < k) (c : Candidate → ℕ) (verify : SampleVerifier hit demand s)
    (sample : Fin s → Candidate)
    (hreject : ¬ TrialProgress hit demand k s c verify sample) :
    BadSample (doublingDistribution c) hit demand (1 / (2 * (k : ℝ))) sample := by
  cases hv : verify sample with
  | inl result => simp [TrialProgress, hv] at hreject
  | inr x =>
    have hn : ¬ (2 * (k : ℝ)) * hitMass hit c x.val ≤ SmallCover.mass c := by
      simpa [TrialProgress, hv] using hreject
    refine ⟨x.val, x.property.1, ?_, x.property.2⟩
    have hkR : (0 : ℝ) < k := by exact_mod_cast hk
    rw [doubling_range_probability]
    apply (div_le_div_iff₀ (by positivity) (mass_pos c)).mpr
    linarith

theorem rejection_probability_le_half (hit : Candidate → Point → Prop)
    (demand : Set Point) (C n k : ℕ) (hC : 0 < C) (hk : 0 < k)
    (htrace : CubicTraceBound hit demand C n) (c : Candidate → ℕ)
    (verify : SampleVerifier hit demand (netSize C n k)) :
    prob (iid (doublingDistribution c) (Fin (netSize C n k)))
      (fun sample => ¬ TrialProgress hit demand k (netSize C n k) c verify sample) ≤ 1 / 2 := by
  have hmono := prob_mono (iid (doublingDistribution c) (Fin (netSize C n k)))
    (fun sample h => rejected_sample_is_bad hit demand k (netSize C n k) hk c verify sample h)
  exact hmono.trans (weighted_net_failure_le_half (doublingDistribution c) hit demand C n k hC hk htrace)

end SmallCover

namespace SmallCover.FiniteProbability

variable {α : Type*} [Fintype α]

theorem repeated_rejection_bound (p : Distribution α) (reject : α → Prop)
    (h : prob p reject ≤ 1 / 2) (t : ℕ) :
    prob (iid p (Fin t)) (fun trials => ∀ j, reject (trials j)) ≤ (1 / 2 : ℝ) ^ t := by
  unfold iid
  rw [prob_pi_forall (fun _ : Fin t => p) (fun _ => reject)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (prob_nonneg p reject) h t

theorem half_geometric_sum_le_two (T : ℕ) :
    (∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t) ≤ 2 := by
  have he : ∀ T : ℕ, (∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t) =
      2 * (1 - (1 / 2 : ℝ) ^ T) := by
    intro T
    induction T with
    | zero => simp
    | succ T ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [he]
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) T]

/-- Every truncated sum of waiting-time tail probabilities is at most two.
This is the tail-sum form of the expected retry-count bound at a fixed state. -/
theorem resampling_tail_sum_le_two (p : Distribution α) (reject : α → Prop)
    (h : prob p reject ≤ 1 / 2) (T : ℕ) :
    (∑ t ∈ Finset.range T,
      prob (iid p (Fin t)) (fun trials => ∀ j, reject (trials j))) ≤ 2 := by
  calc
    _ ≤ ∑ t ∈ Finset.range T, (1 / 2 : ℝ) ^ t :=
      Finset.sum_le_sum fun t _ => repeated_rejection_bound p reject h t
    _ ≤ 2 := half_geometric_sum_le_two T

end SmallCover.FiniteProbability
