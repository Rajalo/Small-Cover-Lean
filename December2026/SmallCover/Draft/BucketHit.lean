import SmallCover.RationalVerifier
import SmallCover.Draft.TicketDraw
import SmallCover.Draft.CountingCost

/-! Evaluate membership in the closed component of a bucket by a rational singleton overlay. This also covers history entries lying on a facet. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.History
set_option maxHeartbeats 2200000

open Finset Lattice
variable {n t s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

abbrev Point := Fin 3 → ℚ
abbrev Bin (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ) (w : Fin t → Point)
    (inside : (Fin n → AffineSign) → Bool) := ↥(rationalWitnessBuckets A b w inside)
abbrev Solid (f : Fin n → Point3 →L[ℝ] ℝ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) :=
  signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)

open RationalVerifier in
def member (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool)
    (u : Point × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) (x : Point) :=
  let a := fun _ : Fin 1 => u.1
  let y := fun _ : Fin 1 => rationalPieceBase A b u.1 u.2
  hit A b 0 a y inside 0 (anchor A b 0 a (fun _ => x) 0)

include hf in
theorem member_exact (u : Bin A b w inside) (x : Point) :
    member A b inside u.val x = true ↔ vectorPoint (fun k => (x k:ℝ)) ∈
      bucketPiece A b (Solid f b inside) u.val := by
  have m := (rationalWitnessBuckets_mem_iff A b w inside _ _).mp u.property
  have ha := (rationalActiveLabels_correct A b _ inside f hf _).mp m.2
  have base := rationalPieceBase_mem A b u.val.1 f hf u.val.2 ⟨ha.choose,ha.choose_spec.1⟩
  have v := pieceAmbient_cellwise f _ _ (signRegion_cellwise _ _ _) _ _ ha base
  exact RationalVerifier.hit_correct A b 0 (fun _ : Fin 1 => u.val.1)
    (fun _ => rationalPieceBase A b u.val.1 u.val.2) inside f hf (fun _ => v)
    0 _ _ (listedPointAnchor_mem _ _ _ _ _ _ _ x)

def power (w : Fin t → Point) (u : Point × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) : ℕ :=
  (univ.filter (fun i => member A b inside u (w i) = true)).card
theorem power_le (u : Point × (Fin n ⊕ (Fin 3 × Bool) → AffineSign)) :
    power A b inside w u ≤ t := (card_filter_le _ _).trans (by simp)

include hf in
theorem power_exact (v : Fin s → Point) (u : Bin A b v inside) :
    power A b inside w u.val = computedBucketExponent A b w (Solid f b inside) u.val := by
  unfold power computedBucketExponent witnessHitCount
  congr 1
  ext i
  simp only [mem_filter,mem_univ,true_and]
  exact member_exact A b v inside hf u _

end SmallCover.Draft.History
