import SmallCover.RationalFeasibility
import SmallCover.IncrementalArrangement

/-! Exact rational witnesses by Fourier--Motzkin back substitution. No
coordinate-size bound is needed for this algebraic construction. -/
open scoped BigOperators

namespace SmallCover

def rationalBetween {I : Type*} (lower upper : Finset I) (l u : I → ℚ) : ℚ :=
  if hl : lower.Nonempty then
    if hu : upper.Nonempty then (lower.sup' hl l + upper.inf' hu u)/2
    else lower.sup' hl l + 1
  else if hu : upper.Nonempty then upper.inf' hu u - 1 else 0

theorem rationalBetween_correct {I : Type*} (lower upper : Finset I)
    (l u : I → ℚ) (s t : I → Bool)
    (h : ∀ i ∈ lower, ∀ j ∈ upper, MixedLE (s i || t j) (l i : ℝ) (u j : ℝ)) :
    (∀ i ∈ lower, MixedLE (s i) (l i : ℝ) (rationalBetween lower upper l u : ℝ)) ∧
      (∀ j ∈ upper, MixedLE (t j) (rationalBetween lower upper l u : ℝ) (u j : ℝ)) := by
  by_cases hl : lower.Nonempty
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hl l
    have hmax (k) (hk : k ∈ lower) : (l k : ℝ) ≤ l i := by
      exact_mod_cast (he ▸ Finset.le_sup' l hk)
    by_cases hu : upper.Nonempty
    · obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_inf' hu u
      have hmin (k) (hk : k ∈ upper) : (u j : ℝ) ≤ u k := by
        exact_mod_cast (hf ▸ Finset.inf'_le u hk)
      simp only [rationalBetween,dif_pos hl,dif_pos hu,he,hf,
        Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
      constructor
      · intro k hk
        have hkmax := hmax k hk
        have hij := (h i hi j hj).le
        have hkj := h k hk j hj
        cases hs : s k <;> cases ht : t j <;>
          simp only [hs,ht,Bool.or_false,Bool.or_true,MixedLE,
            Bool.false_eq_true,if_true,if_false] at * <;> linarith
      · intro k hk
        have hkmin := hmin k hk
        have hij := (h i hi j hj).le
        have hik := h i hi k hk
        cases hs : s i <;> cases ht : t k <;>
          simp only [hs,ht,Bool.false_or,Bool.true_or,MixedLE,
            Bool.false_eq_true,if_true,if_false] at * <;> linarith
    · simp only [rationalBetween,dif_pos hl,dif_neg hu,he,Rat.cast_add,Rat.cast_one]
      exact ⟨fun k hk => MixedLE.of_lt _ (by linarith [hmax k hk]),
        fun k hk => (hu ⟨k,hk⟩).elim⟩
  · by_cases hu : upper.Nonempty
    · obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_inf' hu u
      have hmin (k) (hk : k ∈ upper) : (u j : ℝ) ≤ u k := by
        exact_mod_cast (hf ▸ Finset.inf'_le u hk)
      simp only [rationalBetween,dif_neg hl,dif_pos hu,hf,Rat.cast_sub,Rat.cast_one]
      exact ⟨fun k hk => (hl ⟨k,hk⟩).elim,
        fun k hk => MixedLE.of_lt _ (by linarith [hmin k hk])⟩
    · exact ⟨fun k hk => (hl ⟨k,hk⟩).elim,fun k hk => (hu ⟨k,hk⟩).elim⟩

def rationalBackCoordinate {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin (n+1)) ℚ) (b : I → ℚ) (active : I → Bool) (x : Fin n → ℚ) : ℚ :=
  rationalBetween
    (Finset.univ.filter (fun i => active i = true ∧ A i 0 < 0))
    (Finset.univ.filter (fun i => active i = true ∧ 0 < A i 0))
    (fun i => (b i - ∑ k, A i k.succ * x k)/A i 0)
    (fun i => (b i - ∑ k, A i k.succ * x k)/A i 0)

def rationalMixedPoint : {n : ℕ} → {I : Type*} → [Fintype I] →
    Matrix I (Fin n) ℚ → (I → ℚ) → (I → Bool) → (Fin n → ℚ)
  | 0, _, _, _, _, _ => Fin.elim0
  | _+1, _, _, A, b, active =>
      let x := rationalMixedPoint (fmMatrix A) (fmRhs A b) (rationalFMActive A active)
      Fin.cons (rationalBackCoordinate A b active x) x

theorem rationalBackCoordinate_correct {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin (n+1)) ℚ) (b : I → ℚ) (active strict : I → Bool) (x : Fin n → ℚ)
    (hx : MixedSystem (fun r k => (fmMatrix A r k : ℝ))
      (fun r => ((fmRhs A b r : ℚ) : ℝ)) (fun r => rationalFMActive A active r = true)
      (fmStrict strict) (fun k => (x k : ℝ))) :
    MixedSystem (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ))
      (fun i => active i = true) strict
      (fun k => ((Fin.cons (α := fun _ => ℚ) (rationalBackCoordinate A b active x) x k : ℚ) : ℝ)) := by
  let lower := Finset.univ.filter (fun i => active i = true ∧ A i 0 < 0)
  let upper := Finset.univ.filter (fun i => active i = true ∧ 0 < A i 0)
  let t : I → ℚ := fun i => (b i - ∑ k, A i k.succ * x k)/A i 0
  have hcompat : ∀ i ∈ lower, ∀ j ∈ upper,
      MixedLE (strict i || strict j) (t i : ℝ) (t j : ℝ) := by
    intro i hi j hj
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hr : rationalFMActive A active (.inr (j,i)) = true := by
      simp [rationalFMActive,hi'.1,hj'.1,hi'.2,hj'.2]
    have h := hx (.inr (j,i)) hr
    simp only [fmMatrix,fmRhs,LinearMap.coe_mk,AddHom.coe_mk,
      Rat.cast_sub,Rat.cast_mul,fmStrict] at h
    have hsum : (∑ k, ((A j 0 : ℝ)*(A i k.succ : ℝ) -
        (A i 0 : ℝ)*(A j k.succ : ℝ))*(x k : ℝ)) =
        (A j 0 : ℝ)*(∑ k,(A i k.succ : ℝ)*(x k : ℝ)) -
          (A i 0 : ℝ)*(∑ k,(A j k.succ : ℝ)*(x k : ℝ)) := by
      simp only [sub_mul,Finset.sum_sub_distrib,mul_assoc,Finset.mul_sum]
    rw [hsum] at h
    have h' := (fm_pair_iff (strict j || strict i) (A j 0) (A i 0)
      (∑ k,(A j k.succ : ℝ)*(x k : ℝ)) (∑ k,(A i k.succ : ℝ)*(x k : ℝ))
      (b j) (b i) (by exact_mod_cast hj'.2) (by exact_mod_cast hi'.2)).mp h
    simpa [t,Bool.or_comm] using h'
  obtain ⟨hl,hu⟩ := rationalBetween_correct lower upper t t strict strict hcompat
  intro i hi
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rcases lt_trichotomy (A i 0) 0 with ha | ha | ha
  · have h := hl i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,ha⟩)
    have haR : (A i 0 : ℝ) < 0 := by exact_mod_cast ha
    change MixedLE (strict i) (t i : ℝ) (rationalBackCoordinate A b active x : ℝ) at h
    simp only [t,Rat.cast_div,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul] at h
    cases hs : strict i <;> simp only [hs,MixedLE,Bool.false_eq_true,if_false,if_true] at *
    · have h' := (div_le_iff_of_neg haR).mp h
      linarith
    · have h' := (div_lt_iff_of_neg haR).mp h
      linarith
  · have hr : rationalFMActive A active (.inl i) = true := by simp [rationalFMActive,hi,ha]
    have h := hx (.inl i) hr
    simpa [fmMatrix,fmRhs,fmStrict,ha] using h
  · have h := hu i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,ha⟩)
    have haR : (0 : ℝ) < A i 0 := by exact_mod_cast ha
    change MixedLE (strict i) (rationalBackCoordinate A b active x : ℝ) (t i : ℝ) at h
    simp only [t,Rat.cast_div,Rat.cast_sub,Rat.cast_sum,Rat.cast_mul] at h
    cases hs : strict i <;> simp only [hs,MixedLE,Bool.false_eq_true,if_false,if_true] at *
    · have h' := (le_div_iff₀ haR).mp h
      linarith
    · have h' := (lt_div_iff₀ haR).mp h
      linarith

theorem rationalMixedPoint_correct {n : ℕ} {I : Type*} [Fintype I]
    (A : Matrix I (Fin n) ℚ) (b : I → ℚ) (active strict : I → Bool)
    (h : rationalMixedFeasible A b active strict = true) :
    MixedSystem (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ))
      (fun i => active i = true) strict (fun k => (rationalMixedPoint A b active k : ℝ)) := by
  induction n generalizing I with
  | zero =>
    obtain ⟨x,hx⟩ := (rationalMixedFeasible_correct A b active strict).mp h
    simpa [MixedSystem] using hx
  | succ n ih =>
    exact rationalBackCoordinate_correct A b active strict _
      (ih (fmMatrix A) (fmRhs A b) (rationalFMActive A active) (fmStrict strict) h)

def rationalSignPoint {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℚ) (b : J → ℚ) (σ : J → AffineSign) : Fin n → ℚ :=
  rationalMixedPoint (signMatrix A) (signRhs J b)
    (fun r => if r.2 then decide (σ r.1 ≠ .negative) else decide (σ r.1 ≠ .positive))

theorem rationalSignPoint_correct {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℚ) (b : J → ℚ) (σ : J → AffineSign)
    (h : rationalSignFeasible A b σ = true) :
    ∀ j, (σ j).holds ((∑ k,(A j k : ℝ)*(rationalSignPoint A b σ k : ℝ)) + b j) := by
  apply (sign_system_iff (fun j k => (A j k : ℝ)) (fun j => (b j : ℝ)) σ _).mpr
  have hw := rationalMixedPoint_correct (signMatrix A) (signRhs J b)
    (fun r => if r.2 then decide (σ r.1 ≠ .negative) else decide (σ r.1 ≠ .positive))
    (signStrict σ) h
  intro ⟨j,s⟩ hs
  have ha : (if s then decide (σ j ≠ .negative) else decide (σ j ≠ .positive)) = true := by
    cases s <;> simpa [signActive] using hs
  have hi := hw (j,s) ha
  cases s <;> simpa [signMatrix,signRhs,rationalSignPoint] using hi

theorem rationalSignPoint_spatial {J : Type*} [Fintype J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (σ : J → AffineSign)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (h : rationalSignFeasible A b σ = true) :
    vectorPoint (fun k => (rationalSignPoint A b σ k : ℝ)) ∈
      affineCell f (fun j => (b j : ℝ)) σ := by
  intro j
  simpa only [affineValue,spatialMatrix_apply,hf] using rationalSignPoint_correct A b σ h j

def rationalArrangementPoints (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ) (m : ℕ) :
    Finset (Fin 3 → ℚ) :=
  (rationalArrangementLabels A b m).image (fun σ =>
    rationalSignPoint (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) σ)

/-- Every realized spatial cell gets an explicitly constructed rational point,
including cells on faces, lines, and points of a degenerate arrangement. -/
theorem rationalArrangementPoints_cover
    (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ) (f : ℕ → Point3 →L[ℝ] ℝ)
    (hf : ∀ j k, f j (spatialBasis k) = (A j k : ℝ)) (m : ℕ) (x : Point3) :
    ∃ q ∈ rationalArrangementPoints A b m,
      ∀ j : Fin m,
        affineSign (affineValue (f j.val) (b j.val) (vectorPoint (fun k => (q k : ℝ)))) =
          affineSign (affineValue (f j.val) (b j.val) x) := by
  let σ : Fin m → AffineSign := fun j => affineSign (affineValue (f j.val) (b j.val) x)
  have hx : x ∈ affineCell (fun j : Fin m => f j.val) (fun j => (b j.val : ℝ)) σ :=
    fun _ => affineSign_holds _
  have hm := (rationalArrangementLabels_correct A b f hf m σ).mpr ⟨x,hx⟩
  have he : spatialMatrix (fun j : Fin m => f j.val) = fun j k => (A j.val k : ℝ) := by
    funext j k
    exact hf j.val k
  have hb := (rationalSignFeasible_spatial _ _ _ he σ).mpr ⟨x,hx⟩
  let q := rationalSignPoint (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) σ
  refine ⟨q,Finset.mem_image.mpr ⟨σ,hm,rfl⟩,fun j => ?_⟩
  exact (AffineSign.holds_iff _ _).mp (rationalSignPoint_spatial _ _ σ _ he hb j)

theorem rationalArrangementPoints_card
    (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ) (f : ℕ → Point3 →L[ℝ] ℝ)
    (hf : ∀ j k, f j (spatialBasis k) = (A j k : ℝ)) (m : ℕ) :
    (rationalArrangementPoints A b m).card ≤ 4*(2*m+1)^3 := by
  apply Finset.card_image_le.trans
  apply incrementalLabels_card_le f (fun j => (b j : ℝ))
  intro r σ
  apply rationalSignFeasible_spatial
  funext j k
  exact hf j.val k

end SmallCover
