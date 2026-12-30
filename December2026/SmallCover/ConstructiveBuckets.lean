import SmallCover.ConstructiveWitnessPartition
import SmallCover.RationalActiveCells
import SmallCover.BucketSampling

/-! Computed bucket representatives and a computed map from original codes.
Only rational input data and finite searches occur in these programs. Their
correctness preserves the old sign label, code multiplicities, and each
indexed witness hit. Counting the code fibers remains a separate operation. -/
open scoped BigOperators

namespace SmallCover

def rationalWitnessBuckets {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool) :
    Finset ((Fin 3 → ℚ) × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) :=
  (rationalWitnessParameters A b w).biUnion (fun q =>
    (rationalActiveLabels A b q inside).image (fun σ => (q,σ)))

theorem rationalWitnessBuckets_card {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    (rationalWitnessBuckets A b w inside).card ≤
      1024*(n+7)^3*(2*(n+3*t+6)+1)^24 := by
  unfold rationalWitnessBuckets
  calc
    _ ≤ ∑ q ∈ rationalWitnessParameters A b w,
        ((rationalActiveLabels A b q inside).image (fun σ => (q,σ))).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ rationalWitnessParameters A b w, 32*(n+7)^3 :=
      Finset.sum_le_sum fun q _ => Finset.card_image_le.trans (rationalActiveLabels_card A b q inside f hf)
    _ = (rationalWitnessParameters A b w).card * (32*(n+7)^3) := by simp
    _ ≤ (32*(2*(n+3*t+6)+1)^24) * (32*(n+7)^3) :=
      Nat.mul_le_mul_right _ (rationalWitnessParameters_card A b w f hf)
    _ = _ := by
      generalize (n+7) = s
      generalize (2*(n+3*t+6)+1) = z
      ring

def rationalCodeBucketPair {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) {f : Fin n → Point3 →L[ℝ] ℝ}
    {P : Set Point3} (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) :
    (Fin 3 → ℚ) × (Fin n ⊕ (Fin 3 × Bool) → AffineSign) :=
  (rationalWitnessLookup A b w (rationalTranslationValue c.1),c.2.val.val)

theorem rationalCodeBucket_active {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) {f : Fin n → Point3 →L[ℝ] ℝ}
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) {P : Set Point3}
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) :
    let B := rationalCodeBucketPair A b w c
    (affineCell (piecePlanes f) (pieceOffsets (fun j => (b j : ℝ))
      (vectorPoint (fun k => (B.1 k : ℝ)))) B.2 ∩
      (interior P ∩ unitCube (vectorPoint (fun k => (B.1 k : ℝ))))).Nonempty := by
  classical
  intro B
  have hs := rationalWitnessLookup_preserves A b w f hf (rationalTranslationValue c.1)
  rw [rationalTranslationValue_cast] at hs
  exact (witness_active_label_iff f _ _ (encodedCorner c) _ hs P hP c.2.val.val).mp
    (Finset.mem_filter.mp c.2.property).2

theorem rationalCodeBucket_hits {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) {f : Fin n → Point3 →L[ℝ] ℝ}
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) {P : Set Point3}
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) (i : Fin t) :
    let B := rationalCodeBucketPair A b w c
    vectorPoint (fun k => (w i k : ℝ)) ∈ encodedPiece c ↔
      vectorPoint (fun k => (w i k : ℝ)) ∈ completePiece P
        (vectorPoint (fun k => (B.1 k : ℝ)))
        (vectorPoint (fun k => (rationalPieceBase A b B.1 B.2 k : ℝ))) := by
  intro B
  have ha := rationalCodeBucket_active A b w hf hP c
  have hcell : (affineCell (piecePlanes f) (pieceOffsets (fun j => (b j : ℝ))
      (vectorPoint (fun k => (B.1 k : ℝ)))) B.2).Nonempty :=
    ⟨ha.choose,ha.choose_spec.1⟩
  have hbase := rationalPieceBase_mem A b B.1 f hf B.2 hcell
  have hvalid := pieceAmbient_cellwise f _ P hP _ B.2 ha hbase
  have hs := rationalWitnessLookup_preserves A b w f hf (rationalTranslationValue c.1)
  rw [rationalTranslationValue_cast] at hs
  exact witness_completePiece_hits f _ _ (encodedCorner c) _ hs P hP B.2
    (encodedBase c) _ (pieceCellBase_mem f _ P _ c.2).1 hbase (encodedBase_valid c) hvalid i

theorem rationalCodeBucket_mem {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) H) :
    rationalCodeBucketPair A b w c ∈ rationalWitnessBuckets A b w inside := by
  apply Finset.mem_biUnion.mpr
  refine ⟨(rationalCodeBucketPair A b w c).1,rationalWitnessLookup_mem A b w _,?_⟩
  apply Finset.mem_image.mpr
  refine ⟨c.2.val.val,?_,rfl⟩
  exact (rationalActiveLabels_correct A b _ inside f hf _).mpr
    (rationalCodeBucket_active A b w hf (signRegion_cellwise _ _ _) c)

def computedCandidateBucket {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) H) :
    ↥(rationalWitnessBuckets A b w inside) :=
  ⟨rationalCodeBucketPair A b w c,rationalCodeBucket_mem A b w inside hf c⟩

noncomputable def computedBucketExponent {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (P : Set Point3)
    (B : (Fin 3 → ℚ) × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) : ℕ :=
  witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ)))
    (vectorPoint (fun k => (B.1 k : ℝ)))
    (vectorPoint (fun k => (rationalPieceBase A b B.1 B.2 k : ℝ)))

theorem computedCandidateBucket_exponent {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) H) :
    witnessHitCount (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true))
      (fun i => vectorPoint (fun k => (w i k : ℝ))) (encodedCorner c) (encodedBase c) =
    computedBucketExponent A b w (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true))
      (computedCandidateBucket A b w inside hf c).val := by
  classical
  unfold computedBucketExponent witnessHitCount
  congr 1
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact rationalCodeBucket_hits A b w hf (signRegion_cellwise _ _ _) c i

end SmallCover
