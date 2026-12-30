import SmallCover.SignEvents
import SmallCover.IntegerRealization

/-! Integer coefficients for the offset events, with explicit growth bounds.
The construction uses only addition and multiplication, never division. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

theorem fmMatrix_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℤ) :
    fmMatrix (realMatrix A) = realMatrix (fmMatrix A) := by
  ext r k
  rcases r with i | ⟨i,j⟩ <;> simp [fmMatrix, realMatrix]

theorem fmRhs_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℤ) (b : I → ℤ) :
    fmRhs (realMatrix A) (fun i => (b i : ℝ)) = fun r => (fmRhs A b r : ℝ) := by
  ext r
  rcases r with i | ⟨i,j⟩ <;> simp [fmRhs, realMatrix]

theorem fmEvents_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℤ) (b : I → ℤ) :
    fmEvents (realMatrix A) (fun i => (b i : ℝ)) = fun r => (fmEvents A b r : ℝ) := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    change fmEvents (fmMatrix (realMatrix A)) (fmRhs (realMatrix A) (fun i => (b i : ℝ))) =
      fun r => (fmEvents (fmMatrix A) (fmRhs A b) r : ℝ)
    rw [fmMatrix_cast, fmRhs_cast, ih]

theorem signEvents_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℤ) (b : I → ℤ) :
    signEvents (realMatrix A) (fun i => (b i : ℝ)) = fun r => (signEvents A b r : ℝ) := by
  have hA : signMatrix (realMatrix A) = realMatrix (signMatrix A) := by
    ext ⟨i,s⟩ k; cases s <;> simp [signMatrix, realMatrix]
  have hb : signRhs (R := ℝ) I (fun i => (b i : ℝ)) = fun r => (signRhs (R := ℤ) I b r : ℝ) := by
    ext ⟨i,s⟩; cases s <;> simp [signRhs]
  simp only [signEvents, LinearMap.comp_apply]
  rw [hA, hb, fmEvents_cast]

def fmGrowth : ℕ → ℕ → ℕ
  | 0, B => B
  | n+1, B => fmGrowth n (2 * B^2)

theorem sub_products_bound {a b c d : ℤ} {B : ℕ}
    (ha : |a| ≤ B) (hb : |b| ≤ B) (hc : |c| ≤ B) (hd : |d| ≤ B) :
    |a * b - c * d| ≤ (2 * B^2 : ℕ) := by
  have h1 := mul_le_mul ha hb (abs_nonneg _) (by positivity : (0 : ℤ) ≤ B)
  have h2 := mul_le_mul hc hd (abs_nonneg _) (by positivity : (0 : ℤ) ≤ B)
  have h := abs_sub (a*b) (c*d)
  simp only [abs_mul, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] at *
  nlinarith

theorem fmMatrix_bound {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℤ)
    (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i k, |A i k| ≤ B) :
    ∀ r k, |fmMatrix A r k| ≤ (2 * B^2 : ℕ) := by
  intro r k
  rcases r with i | ⟨i,j⟩
  · have hb : (B : ℤ) ≤ (2 * B^2 : ℕ) := by exact_mod_cast (show B ≤ 2 * B^2 by nlinarith)
    exact (hA i k.succ).trans hb
  · exact sub_products_bound (hA i 0) (hA j k.succ) (hA j 0) (hA i k.succ)

theorem fmRhs_bound {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℤ)
    (b : I → ℤ) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i k, |A i k| ≤ B)
    (hb : ∀ i, |b i| ≤ B) : ∀ r, |fmRhs A b r| ≤ (2 * B^2 : ℕ) := by
  intro r
  rcases r with i | ⟨i,j⟩
  · have h : (B : ℤ) ≤ (2 * B^2 : ℕ) := by exact_mod_cast (show B ≤ 2 * B^2 by nlinarith)
    exact (hb i).trans h
  · exact sub_products_bound (hA i 0) (hb j) (hA j 0) (hb i)

theorem fmEvents_bound {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℤ)
    (b : I → ℤ) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i k, |A i k| ≤ B)
    (hb : ∀ i, |b i| ≤ B) : ∀ r, |fmEvents A b r| ≤ fmGrowth n B := by
  induction n generalizing I B with
  | zero => exact hb
  | succ n ih =>
    exact ih (fmMatrix A) (fmRhs A b) (2*B^2) (by nlinarith)
      (fmMatrix_bound A B hB hA) (fmRhs_bound A b B hB hA hb)

theorem signEvents_bound {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℤ)
    (b : I → ℤ) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i k, |A i k| ≤ B)
    (hb : ∀ i, |b i| ≤ B) : ∀ r, |signEvents A b r| ≤ fmGrowth n B := by
  apply fmEvents_bound _ _ B hB
  · rintro ⟨i,s⟩ k
    cases s <;> simpa [signMatrix] using hA i k
  · rintro ⟨i,s⟩
    cases s <;> simpa [signRhs] using hb i

theorem fmGrowth_three_bits (bits : ℕ) : fmGrowth 3 (2^bits) = 2^(8*bits+7) := by
  simp only [fmGrowth]
  ring_nf

/-- For offsets affine in parameters, event coefficients are obtained by
applying the same integer event map to each parameter column. -/
theorem signEvents_affine_parameters {I N : Type*} [Fintype N] {n : ℕ}
    (A : Matrix I (Fin n) ℤ) (C : Matrix I N ℤ) (d : I → ℤ) (x : N → ℝ) :
    signEvents (realMatrix A)
      (fun i => (∑ k, (C i k : ℝ) * x k) + d i) =
      fun r => (∑ k, (signEvents A (fun i => C i k) r : ℝ) * x k) + signEvents A d r := by
  have he : (fun i => (∑ k, (C i k : ℝ) * x k) + d i) =
      (∑ k, x k • (fun i => (C i k : ℝ))) + (fun i => (d i : ℝ)) := by
    ext i; simp [mul_comm]
  rw [he, map_add, map_sum]
  simp_rw [map_smul, signEvents_cast]
  ext r
  simp [mul_comm]

end SmallCover
