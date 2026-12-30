import SmallCover.Draft.HistoryTotal

/-! Lemma 5 on a rational triangulated input. There is no membership oracle and no supplied sign table. The remaining primitive is fixed-dimensional integer counting. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
open History
variable {n B W t : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3}

theorem from_triangles (F : Counter) (T : Triangulated M P) (co : IsCompact P)
    (inc : FaceIncidence M) (ht : inputHeight M B)
    (w : Fin t → Sample) (hw : ∀ i j, RatBits (w i j) W)
    (x : Sample) (hx : ∀ j, RatBits (x j) W) :
    let H := candidateDenominator n (27*B+5)
    let V := bits B W
    let L := precision n B
    let σ := inside M
    let A := ratA M
    let c := ratB M
    let R := result A c w σ F H
    let h := rate (f:=f M) (H:=H) c w σ
    Solid (f M) c σ = P ∧
    (R:ℝ) = mass h ∧
    (subtotal A c w σ F H x:ℝ) =
      hitMass (fun u : Code (f M) c σ H => fun y => y ∈ encodedPiece u) h (loc x) ∧
    preparation M B + (reading n+1) * (History.work A c (Fin.snoc w x) σ F H V L +
      History.work A c w σ F H V L) ≤ overall F n t B W ∧
    ∀ u : Bin A c w σ, 0 < R → ∀ j : Fin (freq A c w σ F H u),
      (preparation M B:ℝ) + ((reading n:ℝ)+1) *
        ((History.work A c (Fin.snoc w x) σ F H V L:ℝ) + expected A c w σ F H V L u j.val)
        ≤ (overall F n t B W:ℝ) := by
  intro H V L σ A c R h
  have v : W ≤ V := le_max_right _ _
  have z : 27*B+5 ≤ V := le_max_left _ _
  have h1 : Bounded A c w V :=
    ⟨fun i j => (ratBits_integer _ _ ((plane_height ht i).1 j)).mono z,
      fun i => (ratBits_integer _ _ (plane_height ht i).2).mono z,fun i j => (hw i j).mono v⟩
  have Hle : H ≤ 2^L := le_rfl
  obtain ⟨a,r,g,k,d⟩ := charged_history A c w σ (rat_forms M) F h1 Hle x (fun i => (hx i).mono v)
  have l : workBound F n t V L ≤ drawTime F n t V L := by unfold drawTime; omega
  refine ⟨table_exact T co inc,g,k,
    Nat.add_le_add (budget ht).1 (Nat.mul_le_mul_left _ (Nat.add_le_add r (a.trans l))),?_⟩
  intro u p j
  change _ ≤ ((prepareTime n B + (reading n+1) *
    (workBound F n (t+1) V L + drawTime F n t V L):ℕ):ℝ)
  push_cast
  exact add_le_add (Nat.cast_le.mpr (budget ht).1)
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr r) (d u p j)) (add_nonneg (Nat.cast_nonneg _) zero_le_one))

open Trials
theorem triangle_law (F : Counter) (M : Fin n → Triple) (w : Fin t → Sample)
    (B : ℕ) (y : Code (f M) (ratB M) (inside M) (candidateDenominator n (27*B+5))) :
    let A := ratA M
    let c := ratB M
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
        (doublingDistribution (rate (f:=f M) (H:=H) c w σ)).mass y := by
  letI : Nonempty (Code (f M) (ratB M) (inside M) (candidateDenominator n (27*B+5))) := ⟨y⟩
  exact draw_law _ _ w _ (rat_forms M) F y

end SmallCover.Draft.MeshInput
