import SmallCover.Draft.VegasPrice

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

open History
/-! Count at the empty history to initialize the stopping budget.
There is no enumeration of the support. -/
def population (F : Counter) (M : Fin n → Triple) (B : ℕ) (z : Grid3) :=
  result (ratA M) (displacement M z) (Fin.elim0 : Fin 0 → Sample) (inside M) F
    (candidateDenominator n (27*B+5))

theorem initialization (F : Counter) (M : Fin n → Triple) (B : ℕ) (z : Grid3) :
    population F M B z = Fintype.card (label M B z) := by
  have r := result_exact (ratA M) (displacement M z) (Fin.elim0 : Fin 0 → Sample)
    (inside M) (rat_forms M) F (candidateDenominator n (27*B+5))
  have eq : weights M B z (Fin.elim0 : Fin 0 → Sample) = fun _ => 0 := by
    funext c
    simp [weights,History.rate,witnessHitCount]
  have k : (population F M B z : ℝ) = mass (weights M B z (Fin.elim0 : Fin 0 → Sample)) := r
  rw [eq,mass_zero] at k
  exact_mod_cast k

theorem stop_at (F : Counter) (M : Fin n → Triple) (B : ℕ) (z : Grid3) (i : Guess n) :
    8 * number i * Nat.clog 2 (2 * population F M B z) = fuel (label M B z) i := by
  rw [initialization]; rfl

theorem start_price (F : Counter) (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
    (ht : inputHeight M B) (occ : z ∈ occupiedGrid P) :
    preparation M B + (reading n+1) *
      History.work (ratA M) (displacement M z) (Fin.elim0 : Fin 0 → Sample) (inside M) F
        (candidateDenominator n (27*B+5)) (bits B (size n B)) (precision n B) ≤ drawFee F n B := by
  have g := (shifted_cost F T co inc ht occ (Fin.elim0 : Fin 0 → Sample)
    (fun i => Fin.elim0 i) 0 (fun _ => ratBits_zero _)).2.2.2.1
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _).trans
    (g.trans (fee_for F (Nat.zero_le _)))

theorem active_price (F : Counter) (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
    (ht : inputHeight M B) (occ : z ∈ occupiedGrid P) (i : Guess n) (a : Active M B z i)
    (ha : reached i a) (run : a.val.1 < fuel (label M B z) i)
    (x : Sample) (hx : ∀ k, RatBits (x k) (size n B)) :
    let H := candidateDenominator n (27*B+5)
    let c := displacement M z
    let V := bits B (size n B)
    let A := ratA M
    let D := inside M
    ∃ w : Fin a.val.1 → Sample, weights M B z w = a.val.2 ∧
      (result A c w D F H:ℝ) = mass a.val.2 ∧
      (subtotal A c w D F H x:ℝ) = hitMass (hits M B z) a.val.2 (loc x) ∧
      ∀ u : Bin A c w D, 0 < result A c w D F H → ∀ j : Fin (freq A c w D F H u),
        (checkFee n B:ℝ) + ((amount i:ℝ)+1) *
          ((preparation M B:ℝ) + ((reading n:ℝ)+1) *
            ((History.work A c (Fin.snoc w x) D F H V (precision n B):ℝ) +
             expected A c w D F H V (precision n B) u j.val)) ≤ (price F n B:ℝ) := by
  intro H c V A D
  obtain ⟨b,w,eq,small⟩ := reachable T co ht occ i a ha run
  obtain ⟨_,m,g,_,t⟩ := shifted_cost F T co inc ht occ w small x hx
  refine ⟨w,eq.symm,by rw [eq]; exact m,by rw [eq]; exact g,?_⟩
  intro u h j
  have e : (checkFee n B:ℝ) + ((amount i:ℝ)+1)*overall F n a.val.1 B (size n B) ≤ price F n B :=
    by exact_mod_cast per_trial F i b.le
  exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (t u h j)
    (add_nonneg (Nat.cast_nonneg _) zero_le_one))) e

end SmallCover.Draft.Vegas

