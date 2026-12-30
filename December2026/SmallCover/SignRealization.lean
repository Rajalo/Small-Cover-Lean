import SmallCover.StrictRealization
import SmallCover.SignEvents

/-! Bounded common-denominator realization of an entire integer affine sign
vector. Zero signs become two weak inequalities; nonzero signs stay strict. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def labelMatrix {I N : Type*} (A : Matrix I N ℤ) (σ : I → AffineSign) :
    Matrix (I × Bool) N ℤ := fun r k =>
  match σ r.1 with
  | .negative => A r.1 k
  | .zero => if r.2 then -A r.1 k else A r.1 k
  | .positive => -A r.1 k

def labelRhs {I : Type*} (b : I → ℤ) (σ : I → AffineSign) (r : I × Bool) : ℤ :=
  match σ r.1 with
  | .negative => -b r.1
  | .zero => if r.2 then b r.1 else -b r.1
  | .positive => b r.1

theorem label_constraints_iff {I N : Type*} [Fintype N] [DecidableEq N]
    (A : Matrix I N ℤ) (b : I → ℤ) (σ : I → AffineSign) (x : N → ℝ) :
    (∀ r, if signStrict σ r then
      integerForm (labelMatrix A σ r) x < labelRhs b σ r else
      integerForm (labelMatrix A σ r) x ≤ labelRhs b σ r) ↔
    ∀ i, (σ i).holds (integerForm (A i) x + b i) := by
  constructor
  · intro h i
    have h1 := h (i,false)
    have h2 := h (i,true)
    cases hi : σ i <;>
      simp_all [signStrict, labelMatrix, labelRhs, integerForm_apply,
        AffineSign.holds, Finset.sum_neg_distrib] <;> linarith
  · intro h ⟨i,s⟩
    have hi := h i
    cases hσ : σ i <;> cases s <;>
      simp_all [signStrict, labelMatrix, labelRhs, integerForm_apply,
        AffineSign.holds, Finset.sum_neg_distrib] <;> linarith

theorem labelMatrix_bound {I N : Type*} (A : Matrix I N ℤ) (σ : I → AffineSign)
    (B : ℕ) (hA : ∀ i k, |A i k| ≤ B) : ∀ r k, |labelMatrix A σ r k| ≤ B := by
  rintro ⟨i,s⟩ k
  cases h : σ i <;> cases s <;> simpa [labelMatrix, h] using hA i k

/-- Every sign pattern attained in the normalized box has a bounded rational
realization, with no assumed positive lower bound on its strict gaps. -/
theorem bounded_integer_sign_realization {I N : Type*}
    [Fintype I] [Fintype N] [DecidableEq N]
    (A : Matrix I N ℤ) (b : I → ℤ) (bits : ℕ)
    (hA : ∀ i k, |A i k| ≤ (2 : ℕ)^bits)
    (x : N → ℝ) (hbox : ∀ k, -1 ≤ x k ∧ x k ≤ 1) :
    ∃ z : N → ℝ, (∀ k, -1 ≤ z k ∧ z k ≤ 1) ∧
      (∀ i, affineSign (integerForm (A i) z + b i) =
        affineSign (integerForm (A i) x + b i)) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ ((Fintype.card N + 1) *
        ((Fintype.card N + 1) + (2 * Fintype.card I + 2 * Fintype.card N + 2) + 2 * bits)) ∧
        ∃ p : N → ℤ, ∀ k, (q : ℝ) * z k = p k := by
  let σ : I → AffineSign := fun i => affineSign (integerForm (A i) x + b i)
  have hx := (label_constraints_iff A b σ x).mpr (fun i => affineSign_holds _)
  have hbnd := labelMatrix_bound A σ (2^bits) (fun i k => by simpa using hA i k)
  obtain ⟨z, hz, hsys, q, hq, hqb, p, hp⟩ := bounded_strict_integer_realization_bits
    (labelMatrix A σ) (labelRhs b σ) (signStrict σ) bits
    (fun r k => by simpa using hbnd r k) x hbox hx
  refine ⟨z, hz, ?_, q, hq, ?_, p, hp⟩
  · intro i
    exact (AffineSign.holds_iff _ _).mp ((label_constraints_iff A b σ z).mp hsys i)
  · simpa [Fintype.card_prod, Nat.mul_comm] using hqb

end SmallCover
