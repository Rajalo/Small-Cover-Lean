import SmallCover.AdaptiveTrials

/-! Instantiate the adaptive trial analysis with verified weighted samples.
The state contains the accepted-update certificate, so a zero rank can only
mean that a certified cover was found when the budget is feasible. -/
noncomputable section
open scoped Classical BigOperators Topology

namespace SmallCover
open FiniteProbability

variable {Point Candidate : Type*} [Fintype Candidate] [Nonempty Candidate]

abbrev ActiveSamplingState (hit : Candidate → Point → Prop) (demand : Set Point) (k : ℕ) :=
  {tc : ℕ × (Candidate → ℕ) // LightTrace hit demand k tc.1 tc.2}

abbrev SamplingState (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ) :=
  Sum (CoverResult hit demand s) (ActiveSamplingState hit demand k)

def samplingRank (cap : ℕ) {hit : Candidate → Point → Prop} {demand : Set Point} {k s : ℕ} :
    SamplingState hit demand k s → ℕ
  | .inl _ => 0
  | .inr a => cap - a.val.1

def samplingDraw {hit : Candidate → Point → Prop} {demand : Set Point} {k s : ℕ} :
    SamplingState hit demand k s → Distribution (Fin s → Candidate)
  | .inl _ => iid (doublingDistribution (fun _ => 0)) (Fin s)
  | .inr a => iid (doublingDistribution a.val.2) (Fin s)

def samplingNext (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (verify : SampleVerifier hit demand s) :
    SamplingState hit demand k s → (Fin s → Candidate) → SamplingState hit demand k s
  | .inl r, _ => .inl r
  | .inr a, sample => match verify sample with
    | .inl cert => .inl ⟨Finset.univ.image sample,
        by simpa using Finset.card_image_le (f := sample) (s := Finset.univ),
        fun x hx => by
          obtain ⟨i, hi⟩ := cert.property x hx
          exact ⟨sample i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, hi⟩⟩
    | .inr witness =>
      if h : (2 * (k : ℝ)) * hitMass hit a.val.2 witness.val ≤ mass a.val.2 then
        .inr ⟨(a.val.1 + 1, bump hit a.val.2 witness.val),
          LightTrace.step a.property witness.val witness.property.1 h⟩
      else .inr a

def samplingGood (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (verify : SampleVerifier hit demand s) :
    SamplingState hit demand k s → (Fin s → Candidate) → Prop
  | .inl _, _ => True
  | .inr a, sample => TrialProgress hit demand k s a.val.2 verify sample

def initialSamplingState (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ) :
    SamplingState hit demand k s := .inr ⟨(0, fun _ => 0), LightTrace.zero⟩

omit [Nonempty Candidate] in
theorem samplingRank_mono (hit : Candidate → Point → Prop) (demand : Set Point) (k s cap : ℕ)
    (verify : SampleVerifier hit demand s) (state : SamplingState hit demand k s) (sample : Fin s → Candidate) :
    samplingRank cap (samplingNext hit demand k s verify state sample) ≤ samplingRank cap state := by
  cases state with
  | inl r => exact le_rfl
  | inr a =>
    cases hv : verify sample with
    | inl cert => simp [samplingNext, hv, samplingRank]
    | inr witness =>
      simp only [samplingNext, hv]
      split_ifs <;> simp only [samplingRank] <;> omega

omit [Nonempty Candidate] in
theorem samplingRank_progress (hit : Candidate → Point → Prop) (demand : Set Point) (k s cap : ℕ)
    (verify : SampleVerifier hit demand s) (state : SamplingState hit demand k s)
    (hs : 0 < samplingRank cap state) (sample : Fin s → Candidate)
    (hgood : samplingGood hit demand k s verify state sample) :
    samplingRank cap (samplingNext hit demand k s verify state sample) + 1 ≤ samplingRank cap state := by
  cases state with
  | inl r => simp [samplingRank] at hs
  | inr a =>
    cases hv : verify sample with
    | inl cert => simp [samplingNext, hv, samplingRank] at *; omega
    | inr witness =>
      have hl : (2 * (k : ℝ)) * hitMass hit a.val.2 witness.val ≤ mass a.val.2 := by
        simpa [samplingGood, TrialProgress, hv] using hgood
      simp [samplingNext, hv, hl, samplingRank] at *
      omega

theorem samplingGood_probability (hit : Candidate → Point → Prop) (demand : Set Point)
    (C n k : ℕ) (hC : 0 < C) (hk : 0 < k) (htrace : CubicTraceBound hit demand C n)
    (verify : SampleVerifier hit demand (netSize C n k))
    (state : SamplingState hit demand k (netSize C n k)) :
    1 / 2 ≤ prob (samplingDraw state) (samplingGood hit demand k (netSize C n k) verify state) := by
  cases state with
  | inl r =>
    change 1 / 2 ≤ prob (samplingDraw (.inl r)) (fun _ => True)
    rw [prob_true]
    norm_num
  | inr a =>
    have hr := rejection_probability_le_half hit demand C n k hC hk htrace a.val.2 verify
    rw [prob_compl] at hr
    change 1 / 2 ≤ prob (iid (doublingDistribution a.val.2) (Fin (netSize C n k)))
      (TrialProgress hit demand k (netSize C n k) a.val.2 verify)
    linarith

/-- The infinite tail sum counts all trials, including rejected samples and
all adaptive changes of doubling weights. Its value is at most 16*k*b. -/
theorem randomized_search_expected_trials (hit : Candidate → Point → Prop) (demand : Set Point)
    (C n k b : ℕ) (hC : 0 < C) (hk : 0 < k) (htrace : CubicTraceBound hit demand C n)
    (verify : SampleVerifier hit demand (netSize C n k)) :
    (∑' t, survival samplingDraw (samplingNext hit demand k (netSize C n k) verify)
      (samplingRank (8 * k * b)) t (initialSamplingState hit demand k (netSize C n k))) ≤ 16 * k * b ∧
    Filter.Tendsto (fun t => survival samplingDraw (samplingNext hit demand k (netSize C n k) verify)
      (samplingRank (8 * k * b)) t (initialSamplingState hit demand k (netSize C n k)))
      Filter.atTop (𝓝 0) := by
  have hd := rank_drop_of_progress samplingDraw (samplingNext hit demand k (netSize C n k) verify)
    (samplingRank (8 * k * b)) (samplingGood hit demand k (netSize C n k) verify)
    (samplingRank_mono hit demand k (netSize C n k) (8 * k * b) verify)
    (samplingRank_progress hit demand k (netSize C n k) (8 * k * b) verify)
    (fun state _ => samplingGood_probability hit demand C n k hC hk htrace verify state)
  have h := adaptive_expected_trials_le samplingDraw (samplingNext hit demand k (netSize C n k) verify)
    (samplingRank (8 * k * b)) hd (initialSamplingState hit demand k (netSize C n k))
  refine ⟨?_, h.2.2⟩
  calc
    _ ≤ 2 * (samplingRank (8 * k * b) (initialSamplingState hit demand k (netSize C n k)) : ℝ) := h.2.1
    _ = _ := by
      simp only [initialSamplingState, samplingRank, Nat.sub_zero, Nat.cast_mul, Nat.cast_ofNat]
      ring

/-- Under a feasible budget, the process cannot stop by exhausting its rank:
every stopped state contains a certified small cover. -/
theorem samplingRank_zero_is_cover (hit : Candidate → Point → Prop) (demand : Set Point)
    (k b s : ℕ) (hk : 0 < k) (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    (state : SamplingState hit demand k s) (hzero : samplingRank (8 * k * b) state = 0) :
    ∃ result : CoverResult hit demand s, state = .inl result := by
  cases state with
  | inl r => exact ⟨r, rfl⟩
  | inr a =>
    have ht := trace_length_lt_cap hit demand k b hk hb hM O hcover hsize a.property
    simp only [samplingRank] at hzero
    omega

end SmallCover
