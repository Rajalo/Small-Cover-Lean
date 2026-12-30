import SmallCover.FourierMotzkin
import SmallCover.AffineIncidence

/-! A finite, label-independent family of linear offset events determines
feasibility of every mixed system with the given fixed normals. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover
universe u

def FMRows : ℕ → Type u → Type u
  | 0, I => I
  | n + 1, I => FMRows n (FMRow I)

instance fmRowsFintype (n : ℕ) (I : Type u) [Fintype I] : Fintype (FMRows n I) := by
  induction n generalizing I with
  | zero => exact inferInstanceAs (Fintype I)
  | succ n ih => exact ih (FMRow I)

def fmEvents {R : Type*} [CommRing R] : {n : ℕ} → {I : Type u} → (A : Matrix I (Fin n) R) →
    (I → R) →ₗ[R] (FMRows n I → R)
  | 0, _, _ => LinearMap.id
  | _ + 1, _, A => (fmEvents (fmMatrix A)).comp (fmRhs A)

theorem fmRows_card_bound (n : ℕ) (I : Type u) [Fintype I] :
    Fintype.card (FMRows n I) + 1 ≤ (Fintype.card I + 1) ^ (2 ^ n) := by
  induction n generalizing I with
  | zero => simp [FMRows]
  | succ n ih =>
    calc
      _ ≤ (Fintype.card (FMRow I) + 1) ^ (2 ^ n) := ih (FMRow I)
      _ ≤ ((Fintype.card I + 1) ^ 2) ^ (2 ^ n) := by
        apply Nat.pow_le_pow_left
        simp only [FMRow, Fintype.card_sum, Fintype.card_prod]
        nlinarith
      _ = _ := by rw [← pow_mul, pow_succ]; congr 1; omega

theorem mixedLE_zero_iff_of_sign_eq (s : Bool) {a b : ℝ}
    (h : affineSign a = affineSign b) : MixedLE s 0 a ↔ MixedLE s 0 b := by
  have ha := affineSign_holds a
  have hb := affineSign_holds b
  rw [← h] at hb
  clear h
  cases hs : affineSign a <;> cases s <;>
    simp_all [AffineSign.holds, MixedLE] <;> constructor <;> intro h <;> linarith

/-- The linear event map is independent of both activation and strictness.
Agreement of all its three-way signs preserves every such system's feasibility. -/
theorem fmEvents_preserve_feasibility {n : ℕ} {I : Type u} [Fintype I]
    (A : Matrix I (Fin n) ℝ) (b c : I → ℝ)
    (h : ∀ r, affineSign (fmEvents A b r) = affineSign (fmEvents A c r))
    (active : I → Prop) (strict : I → Bool) :
    MixedFeasible A b active strict ↔ MixedFeasible A c active strict := by
  induction n generalizing I with
  | zero =>
    have hs (d : I → ℝ) : MixedFeasible A d active strict ↔
        ∀ i, active i → MixedLE (strict i) 0 (d i) := by
      simp [MixedFeasible, MixedSystem]
    rw [hs, hs]
    exact forall_congr' fun i => imp_congr_right fun _ =>
      mixedLE_zero_iff_of_sign_eq (strict i) (h i)
  | succ n ih =>
    rw [fourier_motzkin_step, fourier_motzkin_step]
    exact ih (fmMatrix A) (fmRhs A b) (fmRhs A c) h
      (fmActive A active) (fmStrict strict)

end SmallCover
