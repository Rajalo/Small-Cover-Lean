import SmallCover.Draft.CountingCost
import SmallCover.EventBits

/-! Costs for incremental sign enumeration in three dimensions. Charge all three child tests, even for rejected extensions. Each call reserves space for three elimination rounds and a rational back substitution. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Lattice
set_option maxHeartbeats 2200000

open Ray
variable {J : Type} (l : List J) (a : J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
def test (m : ℕ) := rationalSignFeasible (fun i : Fin m => A (l.getD i a))
  (fun i : Fin m => b (l.getD i a))
def probe (l : List J) (a : J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) :=
  arrangementFeasibilityCalls (test l a A b) l.length +
    (incrementalLabels (test l a A b) l.length).card + 1
def visits (r : ℕ) := 12*r*(2*r+1)^3 + 4*(2*r+1)^3 + 1
def fmBlock (r : ℕ) := 4096*(2*r+1)^8
def fmWidth (r W : ℕ) := 10000*(W+1) + 256*(r+1)
def arrange (W : ℕ) : Run (Finset (Fin 3 → ℚ)) :=
  ⟨listedArrangementPoints l a A b,bitCharge (fmWidth l.length W)
    (probe l a A b * fmBlock l.length)⟩
def arrangementTime (R W : ℕ) :=
  bitCharge (fmWidth R W) (visits R * fmBlock R)
theorem probe_bound (f : J → Point3 →L[ℝ] ℝ)
    (hf : ∀ i k, f i (spatialBasis k) = (A i k:ℝ)) :
    probe l a A b ≤ visits l.length := by
  let g (i : ℕ) := f (l.getD i a)
  let c (i : ℕ) : ℝ := b (l.getD i a)
  have z (r) (σ : Fin r → AffineSign) : test l a A b r σ = true ↔
      (affineCell (fun j : Fin r => g j.val) (fun j => c j.val) σ).Nonempty := by
    apply rationalSignFeasible_spatial
    funext j k
    exact hf _ _
  exact Nat.add_le_add (Nat.add_le_add
    (arrangementFeasibilityCalls_le g c _ z _) (incrementalLabels_card_le g c _ z _)) le_rfl

theorem arrangement_cost {R W : ℕ} (f : J → Point3 →L[ℝ] ℝ)
    (hf : ∀ i k, f i (spatialBasis k) = (A i k:ℝ)) (hr : l.length ≤ R)
    (hA : ∀ i k, RatBits (A i k) W) (hb : ∀ i, RatBits (b i) W) :
    (arrange l a A b W).work ≤ arrangementTime R W ∧
    ∀ x ∈ (arrange l a A b W).val, ∀ i, RatBits (x i) (616*W+248) := by
  refine ⟨?_,listedArrangementPoints_bits l a A b W hA hb⟩
  have j : probe l a A b ≤ visits R := by
    apply (probe_bound l a A b f hf).trans
    unfold visits
    gcongr
  unfold arrange arrangementTime fmWidth fmBlock
  apply bitCharge_mono <;> gcongr

end SmallCover.Draft.Lattice
