import SmallCover.IntegerEvents
import SmallCover.SignRealization

/-! Polynomial-bit rational realization of the explicit three-dimensional
event signs for offsets that are integer affine functions of bounded parameters. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def eventRealizationExponent (m d bits : ℕ) : ℕ :=
  (d+1) * ((d+1) + (2*(2*m+1)^8 + 2*d + 2) + 2*(8*bits+7))

def parameterOffsets {I N : Type*} [Fintype N]
    (C : Matrix I N ℤ) (d : I → ℤ) (x : N → ℝ) : I → ℝ :=
  fun i => (∑ k, (C i k : ℝ) * x k) + d i

/-- The denominator exponent is an explicit polynomial in the number of
spatial forms, the number of translation parameters, and coefficient bits. -/
theorem bounded_event_parameter_realization {I N : Type*}
    [Fintype I] [Fintype N] [DecidableEq N]
    (A : Matrix I (Fin 3) ℤ) (C : Matrix I N ℤ) (d : I → ℤ) (bits : ℕ)
    (hA : ∀ i k, |A i k| ≤ (2 : ℕ)^bits)
    (hC : ∀ i k, |C i k| ≤ (2 : ℕ)^bits)
    (x : N → ℝ) (hbox : ∀ k, -1 ≤ x k ∧ x k ≤ 1) :
    ∃ z : N → ℝ, (∀ k, -1 ≤ z k ∧ z k ≤ 1) ∧
      (∀ r, affineSign (signEvents (realMatrix A) (parameterOffsets C d z) r) =
        affineSign (signEvents (realMatrix A) (parameterOffsets C d x) r)) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ eventRealizationExponent
        (Fintype.card I) (Fintype.card N) bits ∧
        ∃ p : N → ℤ, ∀ k, (q : ℝ) * z k = p k := by
  let E : Matrix (FMRows 3 (I × Bool)) N ℤ :=
    fun r k => signEvents A (fun i => C i k) r
  let e : FMRows 3 (I × Bool) → ℤ := signEvents A d
  have hE : ∀ r k, |E r k| ≤ (2 : ℕ)^(8*bits+7) := by
    intro r k
    have h := signEvents_bound A (fun i => C i k) (2^bits) Nat.one_le_two_pow
      (fun i k => by simpa using hA i k) (fun i => by simpa using hC i k) r
    simpa [fmGrowth_three_bits, E] using h
  obtain ⟨z,hz,hsigns,q,hq,hqb,p,hp⟩ := bounded_integer_sign_realization
    E e (8*bits+7) hE x hbox
  refine ⟨z,hz,?_,q,hq,?_,p,hp⟩
  · intro r
    have he (y : N → ℝ) : signEvents (realMatrix A) (parameterOffsets C d y) r =
        integerForm (E r) y + e r := by
      simpa [parameterOffsets, integerForm_apply, E, e] using
        congrFun (signEvents_affine_parameters A C d y) r
    rw [he, he]
    exact hsigns r
  · apply hqb.trans
    apply Nat.pow_le_pow_right (by omega)
    unfold eventRealizationExponent
    apply Nat.mul_le_mul_left
    have hcard := signEvents_card_bound (J := I) 3
    norm_num only [show (2:ℕ)^3 = 8 by norm_num] at hcard
    omega

end SmallCover
