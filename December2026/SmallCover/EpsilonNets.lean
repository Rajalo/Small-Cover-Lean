import SmallCover.PairSplitting

/-! Weighted epsilon nets from a trace bound. The demand type is arbitrary.
No finite discretization of demand points is used in these definitions. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover
open FiniteProbability

variable {Point Candidate I : Type*} [Fintype Candidate] [Fintype I] [DecidableEq I]

def sampleTrace (hit : Candidate → Point → Prop) (sample : I → Candidate) (x : Point) :
    Finset I := Finset.univ.filter (fun i => hit (sample i) x)

def traceFamily (hit : Candidate → Point → Prop) (demand : Set Point)
    (sample : I → Candidate) : Finset (Finset I) :=
  Finset.univ.filter (fun T => ∃ x ∈ demand, sampleTrace hit sample x = T)

def pooled (samples : (I → Candidate) × (I → Candidate)) : I × Bool → Candidate :=
  fun z => if z.2 then samples.2 z.1 else samples.1 z.1

def SampleMiss (hit : Candidate → Point → Prop) (sample : I → Candidate) (x : Point) : Prop :=
  ∀ i, ¬ hit (sample i) x

def BadSample (p : Distribution Candidate) (hit : Candidate → Point → Prop)
    (demand : Set Point) (ε : ℝ) (sample : I → Candidate) : Prop :=
  ∃ x ∈ demand, ε ≤ prob p (fun f => hit f x) ∧ SampleMiss hit sample x

def GhostEvent (hit : Candidate → Point → Prop) (demand : Set Point) (r : ℝ)
    (samples : (I → Candidate) × (I → Candidate)) : Prop :=
  ∃ x ∈ demand, SampleMiss hit samples.1 x ∧ r ≤ hits (fun f => hit f x) samples.2

theorem ghost_comparison (p : Distribution Candidate) (hit : Candidate → Point → Prop)
    (demand : Set Point) (ε : ℝ) (hsize : 4 ≤ ε * Fintype.card I) :
    prob (iid p I) (BadSample p hit demand ε) ≤
      2 * prob (product (iid p I) (iid p I))
        (GhostEvent hit demand (ε * Fintype.card I / 4)) := by
  have hprogress (a : I → Candidate) (ha : BadSample p hit demand ε a) :
      (1 : ℝ) / 2 ≤ prob (iid p I) (fun b =>
        GhostEvent hit demand (ε * Fintype.card I / 4) (a, b)) := by
    obtain ⟨x, hx, hh, hm⟩ := ha
    have hg := ghost_success (I := I) p (fun f => hit f x) ε hh hsize
    apply hg.trans
    apply prob_mono
    intro b hb
    exact ⟨x, hx, hm, hb⟩
  have h := event_mul_le_expect (iid p I) (BadSample p hit demand ε)
    (fun a => prob (iid p I) (fun b =>
      GhostEvent hit demand (ε * Fintype.card I / 4) (a, b)))
    (1 / 2) (fun a => prob_nonneg _ _) hprogress
  rw [← prob_product] at h
  linarith

omit [Fintype Candidate] in
theorem pooled_trace_card (hit : Candidate → Point → Prop)
    (samples : (I → Candidate) × (I → Candidate)) (x : Point) :
    ((sampleTrace hit (pooled samples) x).card : ℝ) =
      hits (fun f => hit f x) samples.1 + hits (fun f => hit f x) samples.2 := by
  rw [trace_card_pairs]
  simp [sampleTrace, pooled, hits, Finset.sum_add_distrib]

omit [Fintype Candidate] in
theorem second_hits_le_pool (hit : Candidate → Point → Prop)
    (samples : (I → Candidate) × (I → Candidate)) (b : I → Bool) (x : Point) :
    hits (fun f => hit f x) (flipPairs b samples).2 ≤
      ((sampleTrace hit (pooled samples) x).card : ℝ) := by
  rw [pooled_trace_card]
  unfold hits
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i hi
  cases hb : b i <;> by_cases ha : hit (samples.1 i) x <;>
    by_cases hc : hit (samples.2 i) x <;> simp [flipPairs, hb, ha, hc]

omit [Fintype Candidate] in
theorem fixed_pool_ghost_bound (hit : Candidate → Point → Prop) (demand : Set Point)
    (samples : (I → Candidate) × (I → Candidate)) (r : ℝ) :
    prob (iid fairBit I) (fun b => GhostEvent hit demand r (flipPairs b samples)) ≤
      ((traceFamily hit demand (pooled samples)).card : ℝ) * Real.exp (-r / 2) := by
  let T := traceFamily hit demand (pooled samples)
  have hsub (b : I → Bool) (hb : GhostEvent hit demand r (flipPairs b samples)) :
      ∃ t ∈ T, r ≤ (t.card : ℝ) ∧ MissTrace t b := by
    obtain ⟨x, hx, hm, hr⟩ := hb
    refine ⟨sampleTrace hit (pooled samples) x, ?_,
      hr.trans (second_hits_le_pool hit samples b x), ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hx, rfl⟩
    · intro i
      simpa only [sampleTrace, Finset.mem_filter, Finset.mem_univ, true_and,
        pooled, flipPairs] using hm i
  have hterm (t : Finset (I × Bool)) :
      prob (iid fairBit I) (fun b => r ≤ (t.card : ℝ) ∧ MissTrace t b) ≤
        Real.exp (-r / 2) := by
    by_cases ht : r ≤ (t.card : ℝ)
    · have hp := fixed_trace_miss t
      have he : Real.exp (-(t.card : ℝ) / 2) ≤ Real.exp (-r / 2) :=
        Real.exp_le_exp.mpr (by linarith)
      simpa only [ht, true_and] using hp.trans he
    · simp only [ht, false_and, prob_false]
      exact (Real.exp_pos _).le
  calc
    _ ≤ prob (iid fairBit I) (fun b => ∃ t ∈ T, r ≤ (t.card : ℝ) ∧ MissTrace t b) :=
      prob_mono _ hsub
    _ ≤ ∑ t ∈ T, prob (iid fairBit I) (fun b => r ≤ (t.card : ℝ) ∧ MissTrace t b) :=
      prob_union_bound _ T _
    _ ≤ ∑ _t ∈ T, Real.exp (-r / 2) := Finset.sum_le_sum fun t _ => hterm t
    _ = _ := by simp [T]

/-- The full weighted double-sampling inequality. Only the coverage-pattern
bound is a geometric hypothesis; both probabilistic steps are proved. -/
theorem epsilon_net_failure_bound (p : Distribution Candidate)
    (hit : Candidate → Point → Prop) (demand : Set Point) (ε : ℝ)
    (B : ℕ) (hsize : 4 ≤ ε * Fintype.card I)
    (htrace : ∀ samples : (I → Candidate) × (I → Candidate),
      (traceFamily hit demand (pooled samples)).card ≤ B) :
    prob (iid p I) (BadSample p hit demand ε) ≤
      2 * (B : ℝ) * Real.exp (-ε * Fintype.card I / 8) := by
  have hpool : prob (product (iid p I) (iid p I))
      (GhostEvent hit demand (ε * Fintype.card I / 4)) ≤
      (B : ℝ) * Real.exp (-ε * Fintype.card I / 8) := by
    rw [pair_resampling]
    calc
      _ ≤ expect (product (iid p I) (iid p I))
          (fun _ => (B : ℝ) * Real.exp (-ε * Fintype.card I / 8)) := by
        apply expect_mono
        intro samples
        have h := fixed_pool_ghost_bound hit demand samples (ε * Fintype.card I / 4)
        have hb : ((traceFamily hit demand (pooled samples)).card : ℝ) ≤ B :=
          by exact_mod_cast htrace samples
        have he : -(ε * (Fintype.card I : ℝ) / 4) / 2 = -ε * Fintype.card I / 8 := by ring
        rw [he] at h
        exact h.trans (mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le)
      _ = _ := expect_const _ _
  have hg := ghost_comparison (I := I) p hit demand ε hsize
  linarith

theorem epsilon_net_exists_of_bound (p : Distribution Candidate)
    (hit : Candidate → Point → Prop) (demand : Set Point) (ε : ℝ)
    (B : ℕ) (hsize : 4 ≤ ε * Fintype.card I)
    (htrace : ∀ samples : (I → Candidate) × (I → Candidate),
      (traceFamily hit demand (pooled samples)).card ≤ B)
    (hsmall : 2 * (B : ℝ) * Real.exp (-ε * Fintype.card I / 8) < 1) :
    ∃ sample : I → Candidate, ∀ x ∈ demand,
      ε ≤ prob p (fun f => hit f x) → ∃ i, hit (sample i) x := by
  have hp := (epsilon_net_failure_bound p hit demand ε B hsize htrace).trans_lt hsmall
  obtain ⟨sample, hs⟩ := exists_not_of_prob_lt_one (iid p I) (BadSample p hit demand ε) hp
  refine ⟨sample, ?_⟩
  intro x hx hh
  by_contra hn
  push_neg at hn
  exact hs ⟨x, hx, hh, hn⟩

end SmallCover
