import SmallCover.RationalBits

/-! Description-length bounds for the executed rational witness construction.
The bound depends on the dimension and input height, not the number of rows.
It holds even for an infeasible system; feasibility is needed only for the
separate correctness theorem in `RationalWitness`. -/
open scoped BigOperators

namespace SmallCover

theorem rationalBetween_bits {I : Type*} (lower upper : Finset I) (l u : I → ℚ)
    (bits : ℕ) (hl : ∀ i ∈ lower, RatBits (l i) bits)
    (hu : ∀ i ∈ upper, RatBits (u i) bits) :
    RatBits (rationalBetween lower upper l u) (2*bits+2) := by
  by_cases hL : lower.Nonempty
  · obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' hL l
    by_cases hU : upper.Nonempty
    · obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_inf' hU u
      simp only [rationalBetween,dif_pos hL,dif_pos hU,he,hf]
      convert ((hl i hi).add (hu j hj)).div ratBits_two using 1; omega
    · simp only [rationalBetween,dif_pos hL,dif_neg hU,he]
      exact ((hl i hi).add ratBits_one).mono (by omega)
  · by_cases hU : upper.Nonempty
    · obtain ⟨j,hj,hf⟩ := Finset.exists_mem_eq_inf' hU u
      simp only [rationalBetween,dif_neg hL,dif_pos hU,hf]
      exact ((hu j hj).sub ratBits_one).mono (by omega)
    · simpa [rationalBetween,hL,hU] using ratBits_zero (2*bits+2)

theorem fmMatrix_bits {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℚ)
    (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits) :
    ∀ r k, RatBits (fmMatrix A r k) (4*bits+1) := by
  intro r k
  rcases r with i | ⟨i,j⟩
  · exact (hA i k.succ).mono (by omega)
  · convert ((hA i 0).mul (hA j k.succ)).sub ((hA j 0).mul (hA i k.succ)) using 1; omega

theorem fmRhs_bits {I : Type*} {n : ℕ} (A : Matrix I (Fin (n+1)) ℚ)
    (b : I → ℚ) (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits)
    (hb : ∀ i, RatBits (b i) bits) :
    ∀ r, RatBits (fmRhs A b r) (4*bits+1) := by
  intro r
  rcases r with i | ⟨i,j⟩
  · exact (hb i).mono (by omega)
  · convert ((hA i 0).mul (hb j)).sub ((hA j 0).mul (hb i)) using 1; omega

def rationalWitnessBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, bits =>
      let tail := rationalWitnessBits n (4*bits+1)
      max tail (2*(2*bits+n*(bits+tail+1)+1)+2)

theorem rationalBackCoordinate_bits {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin (n+1)) ℚ) (b : I → ℚ) (active : I → Bool) (x : Fin n → ℚ)
    (bits tail : ℕ) (hA : ∀ i k, RatBits (A i k) bits)
    (hb : ∀ i, RatBits (b i) bits) (hx : ∀ k, RatBits (x k) tail) :
    RatBits (rationalBackCoordinate A b active x)
      (2*(2*bits+n*(bits+tail+1)+1)+2) := by
  have hr (i) : RatBits ((b i - ∑ k, A i k.succ*x k)/A i 0)
      (2*bits+n*(bits+tail+1)+1) := by
    have hs := ratBits_sum Finset.univ (fun k => A i k.succ*x k) (bits+tail)
      (fun k _ => (hA i k.succ).mul (hx k))
    simp only [Finset.card_univ,Fintype.card_fin] at hs
    convert ((hb i).sub hs).div (hA i 0) using 1; omega
  exact rationalBetween_bits _ _ _ _ _ (fun i _ => hr i) (fun i _ => hr i)

theorem rationalMixedPoint_bits {n : ℕ} {I : Type*} [Fintype I]
    (A : Matrix I (Fin n) ℚ) (b : I → ℚ) (active : I → Bool)
    (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits) (hb : ∀ i, RatBits (b i) bits) :
    ∀ k, RatBits (rationalMixedPoint A b active k) (rationalWitnessBits n bits) := by
  induction n generalizing I bits with
  | zero => exact fun k => Fin.elim0 k
  | succ n ih =>
    have ht := ih (fmMatrix A) (fmRhs A b) (rationalFMActive A active) (4*bits+1)
      (fmMatrix_bits A bits hA) (fmRhs_bits A b bits hA hb)
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · exact (rationalBackCoordinate_bits A b active _ bits _ hA hb ht).mono (le_max_right _ _)
    · exact (ht j).mono (le_max_left _ _)

theorem rationalWitnessBits_one (bits : ℕ) : rationalWitnessBits 1 bits = 4*bits+4 := by
  simp only [rationalWitnessBits]
  omega

theorem rationalWitnessBits_two (bits : ℕ) : rationalWitnessBits 2 bits = 38*bits+22 := by
  rw [rationalWitnessBits,rationalWitnessBits_one]
  omega

theorem rationalWitnessBits_three (bits : ℕ) : rationalWitnessBits 3 bits = 616*bits+248 := by
  rw [rationalWitnessBits,rationalWitnessBits_two]
  omega

theorem rationalSignPoint_bits {J : Type*} [Fintype J] {n : ℕ}
    (A : Matrix J (Fin n) ℚ) (b : J → ℚ) (σ : J → AffineSign)
    (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits) (hb : ∀ i, RatBits (b i) bits) :
    ∀ k, RatBits (rationalSignPoint A b σ k) (rationalWitnessBits n bits) := by
  apply rationalMixedPoint_bits
  · rintro ⟨i,s⟩ k
    cases s
    · exact hA i k
    · exact (hA i k).neg
  · rintro ⟨i,s⟩
    cases s
    · exact (hb i).neg
    · exact hb i

/-- Uniform height for every point actually enumerated by the three-dimensional
arrangement algorithm, including lower-dimensional and degenerate cells. -/
theorem rationalArrangementPoints_bits (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ)
    (m bits : ℕ) (hA : ∀ j < m, ∀ k, RatBits (A j k) bits)
    (hb : ∀ j < m, RatBits (b j) bits) (x : Fin 3 → ℚ)
    (hx : x ∈ rationalArrangementPoints A b m) :
    ∀ k, RatBits (x k) (616*bits+248) := by
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
  simpa only [rationalWitnessBits_three] using
    rationalSignPoint_bits (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) σ bits
      (fun j k => hA j.val j.isLt k) (fun j => hb j.val j.isLt)

end SmallCover
