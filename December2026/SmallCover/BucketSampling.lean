import SmallCover.GeometricBuckets
import SmallCover.DerivedNetOracle

/-! Exact weighted sampling law from bucket counts. This verifies the
two-stage reduction, not an integer-point counter or an oracle-cost claim. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {C B : Type*} [Fintype C] [Fintype B]

def bucketCount (key : C → B) (b : B) : ℕ :=
  (Finset.univ.filter (fun c => key c = b)).card

omit [Fintype B] in
theorem bucketCount_key_pos (key : C → B) (c : C) : 0 < bucketCount key (key c) :=
  Finset.card_pos.mpr ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩

theorem bucket_sum (key : C → B) (v : B → ℝ) :
    (∑ b, (bucketCount key b : ℝ)*v b) = ∑ c, v (key c) := by
  have hf (b : B) : (bucketCount key b : ℝ)*v b = ∑ c, if key c = b then v b else 0 := by
    simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,bucketCount]
  simp_rw [hf]
  rw [Finset.sum_comm]
  simp

theorem mass_eq_bucket_counts (key : C → B) (e : B → ℕ) :
    mass (fun c => e (key c)) = ∑ b, (bucketCount key b : ℝ)*(2:ℝ)^(e b) := by
  rw [bucket_sum]
  rfl

def bucketDistribution [Nonempty C] (key : C → B) (e : B → ℕ) :
    FiniteProbability.Distribution B where
  mass b := (bucketCount key b : ℝ)*(2:ℝ)^(e b) / mass (fun c => e (key c))
  nonneg b := div_nonneg (by positivity) (mass_pos _).le
  total := by
    simp only [div_eq_mul_inv,← Finset.sum_mul]
    rw [← mass_eq_bucket_counts]
    exact mul_inv_cancel₀ (ne_of_gt (mass_pos _))

theorem bucketDistribution_empty [Nonempty C] (key : C → B) (e : B → ℕ) (b : B)
    (hb : bucketCount key b = 0) : (bucketDistribution key e).mass b = 0 := by
  simp [bucketDistribution,hb]

/-- Pick a bucket with probability count*weight/total, then pick an original
code uniformly in that bucket. Its marginal law is the exact doubling law. -/
theorem bucket_draw_exact [Nonempty C] (key : C → B) (e : B → ℕ) (c : C) :
    (bucketDistribution key e).mass (key c) * (1/(bucketCount key (key c) : ℝ)) =
      (doublingDistribution (fun x => e (key x))).mass c := by
  have hn : (bucketCount key (key c) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (bucketCount_key_pos key c))
  have hm := ne_of_gt (mass_pos (fun x => e (key x)))
  dsimp [bucketDistribution,doublingDistribution,weight]
  field_simp
  ring

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

theorem geometric_bucket_mass (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (H : ℕ) :
    mass (fun c : EncodedCandidate f b P H => witnessHitCount P w (encodedCorner c) (encodedBase c)) =
      ∑ B : GeometricBucket f b w P,
        (bucketCount (candidateBucket f b w P hP (H := H)) B : ℝ) *
          (2:ℝ)^(geometricBucketExponent f b w P B) := by
  have he : (fun c : EncodedCandidate f b P H =>
      geometricBucketExponent f b w P (candidateBucket f b w P hP c)) =
      (fun c => witnessHitCount P w (encodedCorner c) (encodedBase c)) :=
    funext fun c => (candidateBucket_exponent f b w P hP c).symm
  rw [← he]
  exact mass_eq_bucket_counts _ _

theorem geometric_bucket_draw_exact (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (H : ℕ)
    [Nonempty (EncodedCandidate f b P H)] (c : EncodedCandidate f b P H) :
    (bucketDistribution (candidateBucket f b w P hP (H := H))
      (geometricBucketExponent f b w P)).mass (candidateBucket f b w P hP c) *
        (1/(bucketCount (candidateBucket f b w P hP (H := H)) (candidateBucket f b w P hP c) : ℝ)) =
      (doublingDistribution (fun d : EncodedCandidate f b P H =>
        witnessHitCount P w (encodedCorner d) (encodedBase d))).mass c := by
  have he : (fun d : EncodedCandidate f b P H =>
      geometricBucketExponent f b w P (candidateBucket f b w P hP d)) =
      (fun d => witnessHitCount P w (encodedCorner d) (encodedBase d)) :=
    funext fun d => (candidateBucket_exponent f b w P hP d).symm
  simpa only [he] using bucket_draw_exact (candidateBucket f b w P hP (H := H))
    (geometricBucketExponent f b w P) c

end SmallCover
