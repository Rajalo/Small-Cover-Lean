import SmallCover.MixedBounds

/-! One exact Fourier--Motzkin elimination step for mixed strict/weak systems.
Rows are retained in a universal index type; only activation depends on the
chosen sign label. Thus the event expressions need not enumerate sign labels. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

abbrev FMRow (I : Type*) := I ⊕ (I × I)

def fmMatrix {R I : Type*} [CommRing R] {n : ℕ} (A : Matrix I (Fin (n + 1)) R) :
    Matrix (FMRow I) (Fin n) R
  | .inl i, k => A i k.succ
  | .inr (i, j), k => A i 0 * A j k.succ - A j 0 * A i k.succ

def fmRhs {R I : Type*} [CommRing R] {n : ℕ} (A : Matrix I (Fin (n + 1)) R) :
    (I → R) →ₗ[R] (FMRow I → R) where
  toFun b := fun r => match r with
    | .inl i => b i
    | .inr (i, j) => A i 0 * b j - A j 0 * b i
  map_add' b c := by ext r; rcases r with i | ⟨i,j⟩ <;> simp; ring
  map_smul' c b := by ext r; rcases r with i | ⟨i,j⟩ <;> simp; ring

def fmActive {I : Type*} {n : ℕ} (A : Matrix I (Fin (n + 1)) ℝ)
    (active : I → Prop) : FMRow I → Prop
  | .inl i => active i ∧ A i 0 = 0
  | .inr (i,j) => active i ∧ active j ∧ 0 < A i 0 ∧ A j 0 < 0

def fmStrict {I : Type*} (strict : I → Bool) : FMRow I → Bool
  | .inl i => strict i
  | .inr (i,j) => strict i || strict j

def MixedSystem {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (b : I → ℝ) (active : I → Prop) (strict : I → Bool) (x : Fin n → ℝ) : Prop :=
  ∀ i, active i → MixedLE (strict i) (∑ k, A i k * x k) (b i)

def MixedFeasible {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℝ)
    (b : I → ℝ) (active : I → Prop) (strict : I → Bool) : Prop :=
  ∃ x, MixedSystem A b active strict x

theorem fm_pair_sum {I : Type*} {n : ℕ} (A : Matrix I (Fin (n + 1)) ℝ)
    (i j : I) (x : Fin n → ℝ) :
    (∑ k, fmMatrix A (.inr (i,j)) k * x k) =
      A i 0 * (∑ k, A j k.succ * x k) - A j 0 * (∑ k, A i k.succ * x k) := by
  simp only [fmMatrix, sub_mul, Finset.sum_sub_distrib, mul_assoc, Finset.mul_sum]

/-- Compatibility of one upper and one lower bound, without dividing by a
coefficient of unknown sign. Strictness propagates by Boolean disjunction. -/
theorem fm_pair_iff (s : Bool) (a c d e p q : ℝ) (ha : 0 < a) (hc : c < 0) :
    MixedLE s (a * e - c * d) (a * q - c * p) ↔
      MixedLE s ((q - e) / c) ((p - d) / a) := by
  have hprod : 0 < a * (-c) := mul_pos ha (neg_pos.mpr hc)
  conv_rhs => rw [← MixedLE.mul_pos_iff s hprod]
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hc0 : c ≠ 0 := ne_of_lt hc
  have h1 : a * -c * ((q - e) / c) = a * (e - q) := by field_simp; ring
  have h2 : a * -c * ((p - d) / a) = c * (d - p) := by field_simp; ring
  rw [h1, h2]
  cases s <;> simp only [MixedLE, Bool.false_eq_true, if_false, if_true] <;> constructor <;>
    intro h <;> linarith

/-- Eliminating one variable preserves feasibility, including zero coefficients
and mixtures of strict and weak inequalities. -/
theorem fourier_motzkin_step {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin (n + 1)) ℝ) (b : I → ℝ)
    (active : I → Prop) (strict : I → Bool) :
    MixedFeasible A b active strict ↔
      MixedFeasible (fmMatrix A) (fmRhs A b) (fmActive A active) (fmStrict strict) := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun k => x k.succ, ?_⟩
    intro r hr
    rcases r with i | ⟨i,j⟩
    · have hi := hx i hr.1
      simpa [MixedSystem, Fin.sum_univ_succ, hr.2, fmMatrix, fmRhs, fmStrict] using hi
    · rcases hr with ⟨hi,hj,hai,haj⟩
      have h1 := (MixedLE.mul_pos_iff (strict i) (neg_pos.mpr haj)).mpr (hx i hi)
      have h2 := (MixedLE.mul_pos_iff (strict j) hai).mpr (hx j hj)
      have h := h1.add h2
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at h
      rw [fm_pair_sum]
      change MixedLE (strict i || strict j) _ (A i 0 * b j - A j 0 * b i)
      convert h using 1 <;> ring
  · rintro ⟨x, hx⟩
    let lower := Finset.univ.filter (fun i => active i ∧ A i 0 < 0)
    let upper := Finset.univ.filter (fun i => active i ∧ 0 < A i 0)
    let t : I → ℝ := fun i => (b i - ∑ k, A i k.succ * x k) / A i 0
    have hcompat : ∀ i ∈ lower, ∀ j ∈ upper,
        MixedLE (strict i || strict j) (t i) (t j) := by
      intro i hi j hj
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      have h := hx (.inr (j,i)) ⟨hj'.1, hi'.1, hj'.2, hi'.2⟩
      rw [fm_pair_sum] at h
      have h' := (fm_pair_iff (strict j || strict i) (A j 0) (A i 0)
        (∑ k, A j k.succ * x k) (∑ k, A i k.succ * x k)
        (b j) (b i) hj'.2 hi'.2).mp h
      simpa [Bool.or_comm, t] using h'
    obtain ⟨z, hzlower, hzupper⟩ := finite_mixed_bounds lower upper t t strict strict hcompat
    refine ⟨Fin.cons z x, ?_⟩
    intro i hi
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rcases lt_trichotomy (A i 0) 0 with ha | ha | ha
    · have h := hzlower i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ha⟩)
      dsimp [t] at h
      cases hs : strict i <;> simp only [hs, MixedLE, Bool.false_eq_true, if_false, if_true] at *
      · have h' := (div_le_iff_of_neg ha).mp h
        linarith
      · have h' := (div_lt_iff_of_neg ha).mp h
        linarith
    · have h := hx (.inl i) ⟨hi, ha⟩
      simpa [fmMatrix, fmRhs, fmStrict, ha] using h
    · have h := hzupper i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ha⟩)
      dsimp [t] at h
      cases hs : strict i <;> simp only [hs, MixedLE, Bool.false_eq_true, if_false, if_true] at *
      · have h' := (le_div_iff₀ ha).mp h
        linarith
      · have h' := (lt_div_iff₀ ha).mp h
        linarith

end SmallCover
