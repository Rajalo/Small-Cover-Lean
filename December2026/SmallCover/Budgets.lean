import SmallCover.Basic

/-! Elementary facts for doubling the unknown optimum and choosing a bit cap. -/

namespace SmallCover

theorem first_feasible_guess_lt_twice (opt j : ℕ) (hopt : 0 < opt)
    (hminimal : ∀ i < j, 2 ^ i < opt) : 2 ^ j < 2 * opt := by
  cases j with
  | zero => simp only [pow_zero]; omega
  | succ j =>
    have hj := hminimal j (Nat.lt_succ_self j)
    rw [pow_succ]
    omega

theorem exists_doubling_guess (opt : ℕ) (hopt : 0 < opt) :
    ∃ j : ℕ, opt ≤ 2 ^ j ∧ 2 ^ j < 2 * opt := by
  have hex : ∃ j : ℕ, opt ≤ 2 ^ j := ⟨opt, Nat.le_of_lt Nat.lt_two_pow_self⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  apply first_feasible_guess_lt_twice opt _ hopt
  intro i hi
  exact Nat.lt_of_not_ge (Nat.find_min hex hi)

/-- b is required to be positive even for a one-candidate universe. -/
theorem exists_positive_bit_bound (M : ℕ) : ∃ b : ℕ, 0 < b ∧ M ≤ 2 ^ b := by
  refine ⟨M + 1, by omega, ?_⟩
  have h : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
  omega

end SmallCover
