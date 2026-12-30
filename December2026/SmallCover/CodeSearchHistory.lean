import SmallCover.CodeSampleVerifier

/-! Reachable states of the search with the constructed rational verifier have
rational witness histories satisfying the proved description-size invariant.
The hypothesis on witness origins from BucketDescription is derived here,
instead of being imposed on reachable states. -/
noncomputable section
open scoped Classical BigOperators
namespace SmallCover

variable {n H s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (inside : (Fin n → AffineSign) → Bool) (f : Fin n → Point3 →L[ℝ] ℝ)
  (hf : spatialMatrix f = fun j k => (A j k : ℝ))

theorem codeSamplingRun_history (k : ℕ)
    (trials : List (Fin s → RationalInputCandidate (H := H) b inside f))
    (a : ActiveSamplingState (fun (c : RationalInputCandidate (H := H) b inside f) x => x ∈ encodedPiece c)
      (gridDemand (RationalInputRegion b inside f) 0) k)
    (ha : samplingRun _ _ k s (codeSampleVerifier A b inside f hf)
      (initialSamplingState _ _ k s) trials = .inr a) :
    ∃ w : Fin a.val.1 → Fin 3 → ℚ,
      (∀ i, vectorPoint (fun j => (w i j : ℝ)) ∈ gridDemand (RationalInputRegion b inside f) 0) ∧
      (∀ c, a.val.2 c = historyExponent (fun d x => x ∈ encodedPiece d)
        (fun i => vectorPoint (fun j => (w i j : ℝ))) c) ∧
      (∀ i, ∃ m, ∃ code : Fin m → TranslationCode H,
        ∃ σ : CoverPlaneIndex (Fin n) (Fin m) → AffineSign,
          w i = rationalCoverPoint A b 0 (fun c => rationalTranslationValue (code c)) σ) := by
  have h := samplingWitnessInvariant_run _ _ k s (codeSampleVerifier A b inside f hf)
    (CodeVerifierWitness A b H) (codeSampleVerifier_witness A b inside f hf) trials
    (initialSamplingState _ _ k s) (samplingWitnessInvariant_initial _ _ k s _)
  rw [ha] at h
  obtain ⟨w,hw,hc⟩ := h
  choose q hq hqorig using fun i => (hw i).2
  have he : w = fun i => vectorPoint (fun j => (q i j : ℝ)) := funext hq
  refine ⟨q,?_,?_,hqorig⟩
  · intro i
    rw [← hq i]
    exact (hw i).1
  · simpa only [he] using hc

theorem codeSamplingRun_bounded_history (k bits L : ℕ) (hH : H ≤ 2^L)
    (hA : ∀ j l, RatBits (A j l) bits) (hb : ∀ j, RatBits (b j) bits)
    (trials : List (Fin s → RationalInputCandidate (H := H) b inside f))
    (a : ActiveSamplingState (fun (c : RationalInputCandidate (H := H) b inside f) x => x ∈ encodedPiece c)
      (gridDemand (RationalInputRegion b inside f) 0) k)
    (ha : samplingRun _ _ k s (codeSampleVerifier A b inside f hf)
      (initialSamplingState _ _ k s) trials = .inr a) :
    ∃ w : Fin a.val.1 → Fin 3 → ℚ,
      (∀ c, a.val.2 c = historyExponent (fun d x => x ∈ encodedPiece d)
        (fun i => vectorPoint (fun j => (w i j : ℝ))) c) ∧
      (∀ i l, RatBits (w i l) (616*(max bits (L+1))+248)) ∧
      ∀ B : ↥(rationalWitnessBuckets A b w inside),
        ∀ count : ℕ → List IntegerRow4 → ℕ, ∀ ticket,
          let rows := witnessBucketRows (H := H) A b w inside B
          let queries := selectCountQueries (fun lo hi => count H (rows++translationIndexRows H lo hi))
            (translationIndexDepth H) 0 ticket
          let C := max (max L (256*(616*(max bits (L+1))+248)+84)) (4*(L+2)+1)
          queries.length ≤ 4*(L+2) ∧
            ∀ q ∈ queries, (rows++translationIndexRows H q.1 q.2).length ≤
              10+2*(2*(n+3*a.val.1+6)+1)^8 ∧
              ∀ row ∈ rows++translationIndexRows H q.1 q.2, row.Bits C := by
  obtain ⟨w,_,hc,hw⟩ := codeSamplingRun_history A b inside f hf k trials a ha
  exact ⟨w,hc,verifier_history_bits A b w bits L hH hA hb hw,
    fun B count ticket => bucket_sampling_description A b w inside B count ticket bits L hH hA hb hw⟩

theorem codeVerifier_expected_trials [Nonempty (RationalInputCandidate (H := H) b inside f)]
    (k B : ℕ) (hk : 0 < k) :
    (∑' t, FiniteProbability.survival samplingDraw
      (samplingNext (fun (c : RationalInputCandidate (H := H) b inside f) x => x ∈ encodedPiece c)
        (gridDemand (RationalInputRegion b inside f) 0) k (netSize 6912 n k)
        (codeSampleVerifier A b inside f hf))
      (samplingRank (8*k*B)) t (initialSamplingState _ _ k (netSize 6912 n k))) ≤ 16*k*B := by
  have htrace := completePiece_cubicTraceBound (Candidate := RationalInputCandidate (H := H) b inside f)
    f (fun j => (b j : ℝ))
    (RationalInputRegion b inside f) (signRegion_cellwise f _ _)
    (encodedCorner (H := H) (P := RationalInputRegion b inside f)) encodedBase
    (gridDemand (RationalInputRegion b inside f) 0)
  have htrace' : CubicTraceBound
      (fun (c : RationalInputCandidate (H := H) b inside f) x => x ∈ encodedPiece c)
      (gridDemand (RationalInputRegion b inside f) 0) 6912 n := by
    simpa only [Fintype.card_fin] using htrace
  exact (randomized_search_expected_trials _ _ 6912 n k B (by norm_num) hk htrace'
    (codeSampleVerifier A b inside f hf)).1

end SmallCover
