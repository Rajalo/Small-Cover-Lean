import SmallCover.Draft.VegasTime
import SmallCover.Draft.VegasHeight

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

def size (n B : ℕ) := 616 * max (width B) (precision n B+1) + 248
abbrev Active (M : Fin n → Triple) (B : ℕ) (z : Grid3) (i : Guess n) :=
  ActiveSamplingState (hits M B z) (demand M z) (number i)

def reached (i : Guess n) (a : Active M B z i) :=
  ∃ r : List (Fin (amount i) → label M B z),
    samplingRun _ _ (number i) (amount i) (verify M B z i)
      (initialSamplingState _ _ _ _) r = .inr a

def weights (M : Fin n → Triple) (B : ℕ) (z : Grid3) {t : ℕ} (w : Fin t → Sample) :=
  History.rate (f:=f M) (H:=candidateDenominator n (27*B+5)) (displacement M z) w (inside M)

variable (T : Triangulated M P) (co : IsCompact P) (ht : inputHeight M B)
    (h : z ∈ occupiedGrid P)

omit [NeZero n] in
theorem normal_bits (ht : inputHeight M B) (i : Fin n) (j : Fin 3) :
    RatBits (ratA M i j) (width B) :=
  (ratBits_integer _ _ ((plane_height ht i).1 j)).mono (by unfold width; omega)

include T co ht h in
theorem reachable (i : Guess n) (a : Active M B z i)
    (ha : reached i a) (run : a.val.1 < fuel (label M B z) i) :
    a.val.1 < limit n B ∧ ∃ w : Fin a.val.1 → Sample, a.val.2 = weights M B z w ∧
      ∀ j k, RatBits (w j k) (size n B) := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨w,g,u,_⟩ := codeSamplingRun_bounded_history
    (ratA M) (displacement M z) (inside M) (f M) (rat_forms M) (number i)
    (width B) (precision n B) (H:=candidateDenominator n (27*B+5)) le_rfl
    (normal_bits ht) (offset_bits T co ht h) r a hr
  refine ⟨run.trans_le (fuel_le M B z i),w,funext fun c => ?_,u⟩
  rw [g,historyExponent,weights,History.rate,witnessHitCount,Finset.sum_boole,Nat.cast_id]
  rfl

include T co ht h in
theorem query (i : Guess n) (r : Fin (amount i) → label M B z)
    (x : {x : Point3 // x ∈ demand M z ∧ SampleMiss (hits M B z) r x})
    (g : verify M B z i r = .inr x) :
    ∃ q : Sample, x.val = loc q ∧ ∀ k, RatBits (q k) (size n B) := by
  obtain ⟨q,eq,m,c,s,rfl⟩ := codeSampleVerifier_witness (ratA M) (displacement M z) (inside M)
    (f M) (rat_forms M) r x g
  exact ⟨_,eq,rationalCodeCoverPoint_bits _ _ c s (width B) (precision n B)
    le_rfl (normal_bits ht) (offset_bits T co ht h)⟩

end SmallCover.Draft.Vegas


