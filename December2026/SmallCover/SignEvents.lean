import SmallCover.EliminationEvents

/-! A polynomial-size universal event family for affine sign-label feasibility.
Both orientations of every input row are included. A zero label activates both
weak orientations; a nonzero label activates one strict orientation. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def signMatrix {R J N : Type*} [CommRing R] (A : Matrix J N R) :
    Matrix (J × Bool) N R := fun r k => if r.2 then -A r.1 k else A r.1 k

def signRhs {R : Type*} [CommRing R] (J : Type*) : (J → R) →ₗ[R] (J × Bool → R) where
  toFun b := fun r => if r.2 then b r.1 else -b r.1
  map_add' b c := by ext ⟨j,s⟩; cases s <;> simp [add_comm]
  map_smul' c b := by ext ⟨j,s⟩; cases s <;> simp

def signActive {J : Type*} (σ : J → AffineSign) (r : J × Bool) : Prop :=
  if r.2 then σ r.1 ≠ .negative else σ r.1 ≠ .positive

def signStrict {J : Type*} (σ : J → AffineSign) (r : J × Bool) : Bool :=
  decide (σ r.1 ≠ .zero)

theorem sign_system_iff {J : Type*} {n : ℕ} (A : Matrix J (Fin n) ℝ)
    (b : J → ℝ) (σ : J → AffineSign) (x : Fin n → ℝ) :
    (∀ j, (σ j).holds ((∑ k, A j k * x k) + b j)) ↔
      MixedSystem (signMatrix A) (signRhs J b) (signActive σ) (signStrict σ) x := by
  constructor
  · intro h ⟨j,s⟩ ha
    have hj := h j
    cases hs : σ j <;> cases s <;>
      simp_all [signActive, signStrict, signMatrix, signRhs, MixedLE,
        AffineSign.holds, Finset.sum_neg_distrib] <;> linarith
  · intro h j
    have hn := h (j,false)
    have hp := h (j,true)
    cases hs : σ j <;>
      simp_all [signActive, signStrict, signMatrix, signRhs, MixedLE,
        AffineSign.holds, Finset.sum_neg_distrib] <;> linarith

def signEvents {R J : Type*} [CommRing R] {n : ℕ} (A : Matrix J (Fin n) R) :
    (J → R) →ₗ[R] (FMRows n (J × Bool) → R) :=
  (fmEvents (signMatrix A)).comp (signRhs J)

/-- A single fixed linear map of the offsets determines every realized sign
label. No enumeration of the exponentially many potential labels is used. -/
theorem signEvents_preserve_realized {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℝ) (b c : J → ℝ)
    (h : ∀ r, affineSign (signEvents A b r) = affineSign (signEvents A c r))
    (σ : J → AffineSign) :
    (∃ x : Fin n → ℝ, ∀ j, (σ j).holds ((∑ k, A j k * x k) + b j)) ↔
      ∃ x : Fin n → ℝ, ∀ j, (σ j).holds ((∑ k, A j k * x k) + c j) := by
  simp_rw [sign_system_iff]
  exact fmEvents_preserve_feasibility (signMatrix A) (signRhs J b) (signRhs J c)
    h (signActive σ) (signStrict σ)

theorem signEvents_card_bound {J : Type*} [Fintype J] (n : ℕ) :
    Fintype.card (FMRows n (J × Bool)) + 1 ≤ (2 * Fintype.card J + 1) ^ (2 ^ n) := by
  simpa [Fintype.card_prod, Nat.mul_comm] using fmRows_card_bound n (J × Bool)

end SmallCover
