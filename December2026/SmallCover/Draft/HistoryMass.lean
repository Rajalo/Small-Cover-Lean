import SmallCover.Draft.BucketHit

/-! Total and restricted integer masses. Refining by a query point must not increment the exponent used for pricing. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.History
set_option maxHeartbeats 2200000

open Finset Lattice
variable {n t s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

abbrev Code (f : Fin n → Point3 →L[ℝ] ℝ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (H : ℕ) :=
  EncodedCandidate f (fun j => (b j:ℝ)) (Solid f b inside) H
variable (F : Counter)
def freq (H : ℕ) (B : Bin A b w inside) :=
  F.count H (witnessBucketRows (H:=H) A b w inside B)
def score (B : Bin A b w inside) := power A b inside w B.val
def result (H : ℕ) := Trials.total (freq A b w inside F H) (score A b w inside)
def rate (x : Code f b inside H) :=
  witnessHitCount (Solid f b inside) (fun i => vectorPoint (fun k => (w i k:ℝ)))
    (encodedCorner x) (encodedBase x)

def subtotal (H : ℕ) (x : Point) :=
  ∑ B : Bin A b (Fin.snoc w x) inside,
    freq A b (Fin.snoc w x) inside F H B *
      if member A b inside B.val x then 2^power A b inside w B.val else 0

theorem rate_exact (c : Code f b inside H) :
    score A b w inside (computedCandidateBucket A b w inside hf c) = rate b w inside c := by
  rw [score,power_exact A b w inside hf]
  exact (computedCandidateBucket_exponent A b w inside hf c).symm

include hf in
theorem result_exact (H : ℕ) :
    (result A b w inside F H:ℝ) = mass (rate (f:=f) (H:=H) b w inside) := by
  have g := Trials.total_eq (computedCandidateBucket (H:=H) A b w inside hf)
    (freq A b w inside F H) (score A b w inside)
    (bucket_rows_count A b w inside hf F.count F.exactCount)
  rw [result,g]
  exact congrArg mass (funext (rate_exact A b w inside hf))

include hf in
theorem subtotal_exact (H : ℕ) (x : Point) :
    (subtotal A b w inside F H x:ℝ) =
    hitMass (fun c : Code f b inside H => fun y => y ∈ encodedPiece c)
      (rate b w inside) (vectorPoint (fun k => (x k:ℝ))) := by
  unfold subtotal rate
  rw [refined_bucket_hit_mass A b w inside hf F.count F.exactCount]
  push_cast
  apply sum_congr rfl
  intro B _
  simp only [power_exact A b w inside hf _ B,member_exact A b _ inside hf B, freq,Solid]

end SmallCover.Draft.History
