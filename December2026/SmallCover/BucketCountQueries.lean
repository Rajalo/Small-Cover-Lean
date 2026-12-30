import SmallCover.LatticeSampling

/-! Connect four-dimensional counts to the original buckets and to the mass
of a new query point. Refining by that point does not change the old weights. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

theorem bucket_rows_count (count : ℕ → List IntegerRow4 → ℕ) (hcount : ExactCodeCounter count)
    (B : ↥(rationalWitnessBuckets A b w inside)) :
    count H (witnessBucketRows (H := H) A b w inside B) =
      bucketCount (computedCandidateBucket (H := H) A b w inside hf) B := by
  rw [hcount,computed_bucket_count_lattice A b w inside hf B]
  apply congrArg Finset.card
  ext e
  simp only [rowCodeSet,Finset.mem_filter,witnessBucketRows_correct]
  exact and_iff_right_of_imp (fun h => (Finset.mem_filter.mp h).1)

def bucketPiece (P : Set Point3)
    (B : (Fin 3 → ℚ) × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) : Set Point3 :=
  completePiece P (vectorPoint (fun k => (B.1 k : ℝ)))
    (vectorPoint (fun k => (rationalPieceBase A b B.1 B.2 k : ℝ)))

theorem refined_bucket_old_exponent (x : Fin 3 → ℚ)
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)) H) :
    let P := signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)
    witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ))) (encodedCorner c) (encodedBase c) =
      computedBucketExponent A b w P (computedCandidateBucket A b (Fin.snoc w x) inside hf c).val := by
  intro P
  unfold computedBucketExponent witnessHitCount
  congr 1
  ext i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have h := rationalCodeBucket_hits A b (Fin.snoc w x) hf (signRegion_cellwise _ _ _) c i.castSucc
  simpa only [Fin.snoc_castSucc] using h

theorem refined_bucket_query_hit (x : Fin 3 → ℚ)
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)) H) :
    let P := signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)
    vectorPoint (fun k => (x k : ℝ)) ∈ encodedPiece c ↔
      vectorPoint (fun k => (x k : ℝ)) ∈
        bucketPiece A b P (computedCandidateBucket A b (Fin.snoc w x) inside hf c).val := by
  intro P
  have h := rationalCodeBucket_hits A b (Fin.snoc w x) hf (signRegion_cellwise _ _ _) c (Fin.last t)
  simpa only [Fin.snoc_last] using h

include hf in
/-- Append x only to refine the partition. The exponent on the right is still
computed from the old history w, so this is a query before the next update. -/
theorem refined_bucket_hit_mass (count : ℕ → List IntegerRow4 → ℕ)
    (hcount : ExactCodeCounter count) (x : Fin 3 → ℚ) :
    let P := signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)
    hitMass (fun c : EncodedCandidate f (fun j => (b j : ℝ)) P H => fun y => y ∈ encodedPiece c)
      (fun c => witnessHitCount P (fun i => vectorPoint (fun k => (w i k : ℝ)))
        (encodedCorner c) (encodedBase c)) (vectorPoint (fun k => (x k : ℝ))) =
    ∑ B : ↥(rationalWitnessBuckets A b (Fin.snoc w x) inside),
      (count H (witnessBucketRows (H := H) A b (Fin.snoc w x) inside B) : ℝ) *
        (if vectorPoint (fun k => (x k : ℝ)) ∈ bucketPiece A b P B.val
         then (2 : ℝ)^computedBucketExponent A b w P B.val else 0) := by
  intro P
  simp_rw [bucket_rows_count A b (Fin.snoc w x) inside hf count hcount]
  rw [bucket_sum]
  apply Finset.sum_congr rfl
  intro c _
  dsimp [weight]
  rw [refined_bucket_old_exponent A b w inside hf x c]
  simp only [refined_bucket_query_hit A b w inside hf x c]
  rfl

end SmallCover
