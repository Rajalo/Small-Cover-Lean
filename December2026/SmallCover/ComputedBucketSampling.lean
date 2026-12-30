import SmallCover.ConstructiveBuckets

/-! The exact mass and sampling identities now use the computed bucket map,
rather than the earlier map defined by classical parameter representatives.
They still require actual fiber counts and uniform sampling within fibers. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

theorem computed_bucket_mass :
    let P := signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)
    mass (fun c : EncodedCandidate f (fun j => (b j : ℝ)) P H =>
      witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ))) (encodedCorner c) (encodedBase c)) =
    ∑ B : ↥(rationalWitnessBuckets A b w inside),
      (bucketCount (computedCandidateBucket (H := H) A b w inside hf) B : ℝ) *
        (2:ℝ)^(computedBucketExponent A b w P B.val) := by
  intro P
  have he : (fun c : EncodedCandidate f (fun j => (b j : ℝ)) P H =>
      computedBucketExponent A b w P (computedCandidateBucket A b w inside hf c).val) =
      (fun c => witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ)))
        (encodedCorner c) (encodedBase c)) :=
    funext fun c => (computedCandidateBucket_exponent A b w inside hf c).symm
  have hm := mass_eq_bucket_counts (computedCandidateBucket (H := H) A b w inside hf)
    (fun B => computedBucketExponent A b w P B.val)
  rw [he] at hm
  exact hm

theorem computed_bucket_draw_exact
    [Nonempty (EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) H)]
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) H) :
    let P := signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)
    let key := computedCandidateBucket (H := H) A b w inside hf
    (bucketDistribution key (fun B => computedBucketExponent A b w P B.val)).mass (key c) *
      (1/(bucketCount key (key c) : ℝ)) =
      (doublingDistribution (fun d : EncodedCandidate f (fun j => (b j : ℝ)) P H =>
        witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ)))
          (encodedCorner d) (encodedBase d))).mass c := by
  intro P key
  have he : (fun d : EncodedCandidate f (fun j => (b j : ℝ)) P H =>
      computedBucketExponent A b w P (key d).val) =
      (fun d => witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ)))
        (encodedCorner d) (encodedBase d)) :=
    funext fun d => (computedCandidateBucket_exponent A b w inside hf d).symm
  rw [← he]
  exact bucket_draw_exact key (fun B => computedBucketExponent A b w P B.val) c

end SmallCover
