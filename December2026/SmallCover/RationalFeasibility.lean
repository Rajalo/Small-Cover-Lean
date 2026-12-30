import SmallCover.SpatialEvents

/-! An executable exact feasibility decision for rational affine cells.
The Boolean computation eliminates coordinates over Q. Correctness is stated
over R, so infeasibility rules out real points, not just rational ones. -/
open scoped BigOperators

namespace SmallCover

def rationalFMActive {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℚ)
    (active : I → Bool) : FMRow I → Bool
  | .inl i => active i && decide (A i 0 = 0)
  | .inr (i,j) => active i && active j && decide (0 < A i 0) && decide (A j 0 < 0)

def rationalMixedFeasible : {n : ℕ} → {I : Type*} → [Fintype I] →
    Matrix I (Fin n) ℚ → (I → ℚ) → (I → Bool) → (I → Bool) → Bool
  | 0, _, _, _, b, active, strict =>
      decide (∀ i, active i = true → if strict i then 0 < b i else 0 ≤ b i)
  | _+1, _, _, A, b, active, strict =>
      rationalMixedFeasible (fmMatrix A) (fmRhs A b)
        (rationalFMActive A active) (fmStrict strict)

def rationalSignFeasible {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℚ) (b : J → ℚ) (σ : J → AffineSign) : Bool :=
  rationalMixedFeasible (signMatrix A) (signRhs J b)
    (fun r => if r.2 then decide (σ r.1 ≠ .negative) else decide (σ r.1 ≠ .positive))
    (signStrict σ)

theorem rationalMixedFeasible_correct {n : ℕ} {I : Type*} [Fintype I]
    (A : Matrix I (Fin n) ℚ) (b : I → ℚ) (active strict : I → Bool) :
    rationalMixedFeasible A b active strict = true ↔
      MixedFeasible (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ))
        (fun i => active i = true) strict := by
  induction n generalizing I with
  | zero =>
    simp only [rationalMixedFeasible, decide_eq_true_eq, MixedFeasible, MixedSystem,
      Finset.univ_eq_empty, Finset.sum_empty]
    simp only [exists_const]
    apply forall_congr'
    intro i
    apply imp_congr_right
    intro _
    cases hs : strict i <;> simp [hs, MixedLE]
  | succ n ih =>
    rw [rationalMixedFeasible, ih, fourier_motzkin_step]
    have hm : (fun r k => (fmMatrix A r k : ℝ)) =
        fmMatrix (fun i k => (A i k : ℝ)) := by
      ext r k
      rcases r with i | ⟨i,j⟩ <;> simp [fmMatrix]
    have hb : (fun r => (fmRhs A b r : ℝ)) =
        fmRhs (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ)) := by
      ext r
      rcases r with i | ⟨i,j⟩ <;> simp [fmRhs]
    have ha : (fun r => rationalFMActive A active r = true) =
        fmActive (fun i k => (A i k : ℝ)) (fun i => active i = true) := by
      funext r
      apply propext
      rcases r with i | ⟨i,j⟩ <;> simp [rationalFMActive, fmActive, and_assoc]
    rw [hm, hb, ha]

theorem rationalSignFeasible_correct {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℚ) (b : J → ℚ) (σ : J → AffineSign) :
    rationalSignFeasible A b σ = true ↔
      ∃ x : Fin n → ℝ, ∀ j, (σ j).holds ((∑ k, (A j k : ℝ) * x k) + b j) := by
  rw [rationalSignFeasible, rationalMixedFeasible_correct]
  simp_rw [sign_system_iff]
  have hm : (fun r k => (signMatrix A r k : ℝ)) =
      signMatrix (fun j k => (A j k : ℝ)) := by
    ext ⟨j,s⟩ k
    cases s <;> simp [signMatrix]
  have hb : (fun r => ((signRhs (R := ℚ) J b r : ℚ) : ℝ)) =
      signRhs J (fun j => (b j : ℝ)) := by
    ext ⟨j,s⟩
    cases s <;> simp [signRhs]
  have ha : (fun r : J × Bool =>
      (if r.2 then decide (σ r.1 ≠ .negative) else decide (σ r.1 ≠ .positive)) = true) =
      signActive σ := by
    funext ⟨j,s⟩
    cases s <;> simp [signActive]
  rw [hm, hb, ha]
  rfl

theorem rationalSignFeasible_spatial {J : Type*} [Fintype J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (σ : J → AffineSign) :
    rationalSignFeasible A b σ = true ↔ (affineCell f (fun j => (b j : ℝ)) σ).Nonempty := by
  rw [rationalSignFeasible_correct]
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨vectorPoint x, fun j => ?_⟩
    simpa only [affineValue, spatialMatrix_apply, hf] using hx j
  · rintro ⟨x,hx⟩
    refine ⟨![x.1,x.2.1,x.2.2], fun j => ?_⟩
    have h := hx j
    have he : vectorPoint ![x.1,x.2.1,x.2.2] = x := rfl
    change (σ j).holds (affineValue (f j) (b j) x) at h
    rw [← he, affineValue, spatialMatrix_apply, hf] at h
    exact h

/-- Terminal row count for the three elimination rounds. This is a size bound
on the executed algebraic system, not a bit-cost or machine-time theorem. -/
theorem rationalSignFeasible_terminal_rows (m : ℕ) :
    Fintype.card (FMRows 3 (Fin m × Bool)) + 1 ≤ (2*m+1)^8 := by
  simpa using signEvents_card_bound (J := Fin m) 3

end SmallCover
