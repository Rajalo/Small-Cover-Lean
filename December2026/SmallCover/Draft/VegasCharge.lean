import SmallCover.Draft.VegasReach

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
variable {t : ℕ}
theorem shifted_cost (F : Counter) (T : Triangulated M P) (co : IsCompact P)
    (inc : FaceIncidence M) (ht : inputHeight M B) (occ : z ∈ occupiedGrid P)
    (w : Fin t → Sample) (hw : ∀ i j, RatBits (w i j) (size n B))
    (x : Sample) (hx : ∀ j, RatBits (x j) (size n B)) :
    let H := candidateDenominator n (27*B+5)
    let V := bits B (size n B)
    let L := precision n B
    let σ := inside M
    let A := ratA M
    let c := displacement M z
    let R := result A c w σ F H
    let h := History.rate (f:=f M) (H:=H) c w σ
    Solid (f M) c σ = localRegion P (gridCorner z) ∧
    (R:ℝ) = mass h ∧
    (subtotal A c w σ F H x:ℝ) =
      hitMass (fun u : Code (f M) c σ H => fun y => y ∈ encodedPiece u) h (loc x) ∧
    preparation M B + (reading n+1) * (History.work A c (Fin.snoc w x) σ F H V L +
      History.work A c w σ F H V L) ≤ overall F n t B (size n B) ∧
    ∀ u : Bin A c w σ, 0 < R → ∀ j : Fin (freq A c w σ F H u),
      (preparation M B:ℝ) + ((reading n:ℝ)+1) *
        ((History.work A c (Fin.snoc w x) σ F H V L:ℝ) + expected A c w σ F H V L u j.val)
        ≤ (overall F n t B (size n B):ℝ) := by
  intro H V L σ A c R h
  have v : (size n B) ≤ V := le_max_right _ _
  have Z : width B ≤ V := le_trans (by unfold size; omega : width B ≤ size n B) v
  have h1 : Bounded A c w V :=
    ⟨fun i j => (normal_bits ht i j).mono Z,
      fun i => (offset_bits T co ht occ i).mono Z,fun i j => (hw i j).mono v⟩
  have Hle : H ≤ 2^L := le_rfl
  obtain ⟨a,r,g,k,d⟩ := charged_history A c w σ (rat_forms M) F h1 Hle x (fun i => (hx i).mono v)
  have l : workBound F n t V L ≤ drawTime F n t V L := by unfold drawTime; omega
  refine ⟨translate T co inc z,g,k,
    Nat.add_le_add (budget ht).1 (Nat.mul_le_mul_left _ (Nat.add_le_add r (a.trans l))),?_⟩
  intro u p j
  change _ ≤ ((prepareTime n B + (reading n+1) *
    (workBound F n (t+1) V L + drawTime F n t V L):ℕ):ℝ)
  push_cast
  exact add_le_add (Nat.cast_le.mpr (budget ht).1)
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr r) (d u p j)) (add_nonneg (Nat.cast_nonneg _) zero_le_one))

open Trials
theorem shifted_law (F : Counter) (M : Fin n → Triple) (w : Fin t → Sample)
    (B : ℕ) (y : Code (f M) (displacement M z) (inside M) (candidateDenominator n (27*B+5))) :
    let A := ratA M
    let c := displacement M z
    let σ := inside M
    let H := candidateDenominator n (27*B+5)
    letI : Nonempty (Code (f M) c σ H) := ⟨y⟩
    let u := computedCandidateBucket (H:=H) A c w σ (rat_forms M) y
    let S := result A c w σ F H
    let N := freq A c w σ F H u
    let val := fun j => freq A c w σ F H j * 2^score A c w σ j
    let copies : ℕ := ∑ i ∈ Finset.range S,
      if chooseBucket val Finset.univ.toList i = some u then 1 else 0
    0 < S ∧ 0 < N ∧ (∃! j, draw A c w σ (rat_forms M) F H u j = y) ∧
      (copies:ℝ) * (∑' k : ℕ, reject S ^ k * (1/(2:ℝ)^Nat.clog 2 S)) *
        (∑' k : ℕ, reject N ^ k * (1/(2:ℝ)^Nat.clog 2 N)) =
        (doublingDistribution (History.rate (f:=f M) (H:=H) c w σ)).mass y := by
  letI : Nonempty (Code (f M) (displacement M z) (inside M) (candidateDenominator n (27*B+5))) := ⟨y⟩
  exact draw_law _ _ w _ (rat_forms M) F y

end SmallCover.Draft.Vegas

