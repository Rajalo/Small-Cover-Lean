import SmallCover.Basic

/-! Finite systems of lower and upper bounds, retaining strict inequalities. -/
noncomputable section
open scoped Classical

namespace SmallCover

def MixedLE (strict : Bool) (a b : ℝ) : Prop := if strict then a < b else a ≤ b

theorem MixedLE.le {s : Bool} {a b : ℝ} (h : MixedLE s a b) : a ≤ b := by
  cases s <;> simp_all [MixedLE]
  exact h.le

theorem MixedLE.of_lt (s : Bool) {a b : ℝ} (h : a < b) : MixedLE s a b := by
  cases s <;> simp_all [MixedLE]
  exact h.le

theorem MixedLE.add {s t : Bool} {a b c d : ℝ}
    (h : MixedLE s a b) (k : MixedLE t c d) : MixedLE (s || t) (a + c) (b + d) := by
  cases s <;> cases t <;> simp_all [MixedLE] <;> linarith

theorem MixedLE.mul_pos_iff (s : Bool) {a b c : ℝ} (hc : 0 < c) :
    MixedLE s (c * a) (c * b) ↔ MixedLE s a b := by
  cases s <;> simp [MixedLE, mul_lt_mul_left hc, mul_le_mul_left hc]

theorem MixedLE.sub_iff (s : Bool) (a b c : ℝ) :
    MixedLE s (a - c) (b - c) ↔ MixedLE s a b := by
  cases s <;> simp [MixedLE]

/-- Every finite compatible list of strict/weak lower and upper bounds has a
common solution. Empty lists on either side are allowed. -/
theorem finite_mixed_bounds {I : Type*} [Fintype I]
    (lower upper : Finset I) (l u : I → ℝ) (s t : I → Bool)
    (h : ∀ i ∈ lower, ∀ j ∈ upper, MixedLE (s i || t j) (l i) (u j)) :
    ∃ x : ℝ, (∀ i ∈ lower, MixedLE (s i) (l i) x) ∧
      (∀ j ∈ upper, MixedLE (t j) x (u j)) := by
  by_cases hl : lower.Nonempty
  · obtain ⟨i, hi, himax⟩ := Finset.exists_max_image lower l hl
    by_cases hu : upper.Nonempty
    · obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image upper u hu
      refine ⟨(l i + u j) / 2, ?_, ?_⟩
      · intro k hk
        have hkmax := himax k hk
        have hij := (h i hi j hj).le
        have hkj := h k hk j hj
        cases hs : s k <;> cases ht : t j <;>
          simp only [hs, ht, Bool.or_false, Bool.or_true, MixedLE, Bool.false_eq_true, if_true, if_false] at * <;>
          linarith
      · intro k hk
        have hkmin := hjmin k hk
        have hij := (h i hi j hj).le
        have hik := h i hi k hk
        cases hs : s i <;> cases ht : t k <;>
          simp only [hs, ht, Bool.false_or, Bool.true_or, MixedLE, Bool.false_eq_true, if_true, if_false] at * <;>
          linarith
    · refine ⟨l i + 1, ?_, ?_⟩
      · intro k hk
        exact MixedLE.of_lt _ (by linarith [himax k hk])
      · intro k hk
        exact (hu ⟨k, hk⟩).elim
  · by_cases hu : upper.Nonempty
    · obtain ⟨j, hj, hjmin⟩ := Finset.exists_min_image upper u hu
      refine ⟨u j - 1, ?_, ?_⟩
      · intro k hk
        exact (hl ⟨k, hk⟩).elim
      · intro k hk
        exact MixedLE.of_lt _ (by linarith [hjmin k hk])
    · exact ⟨0, fun i hi => (hl ⟨i, hi⟩).elim, fun j hj => (hu ⟨j, hj⟩).elim⟩

end SmallCover
