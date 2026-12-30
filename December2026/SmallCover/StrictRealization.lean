import SmallCover.IntegerRealization

/-! Common-slack rational realization of bounded mixed strict/weak systems. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]

abbrev SlackRow (I N : Type*) := I ⊕ ((N × Bool) ⊕ Bool)

def slackMatrix (A : Matrix I N ℤ) (strict : I → Bool) : Matrix (SlackRow I N) (Option N) ℤ
  | .inl i, none => if strict i then 1 else 0
  | .inl i, some j => A i j
  | .inr (.inl (j, upper)), c => if c = some j then (if upper then 1 else -1) else 0
  | .inr (.inr upper), c => if c = none then (if upper then 1 else -1) else 0

def slackRhs (b : I → ℤ) : SlackRow I N → ℤ
  | .inl i => b i
  | .inr (.inl _) => 1
  | .inr (.inr upper) => if upper then 1 else 0

def slackPolytope (A : Matrix I N ℤ) (b : I → ℤ) (strict : I → Bool) : Set (Option N → ℝ) :=
  halfspacePolytope (fun i => integerForm (slackMatrix A strict i)) (fun i => (slackRhs b i : ℝ))

omit [Fintype I] in
theorem slackPolytope_mem (A : Matrix I N ℤ) (b : I → ℤ) (strict : I → Bool)
    (y : Option N → ℝ) :
    y ∈ slackPolytope A b strict ↔
      (∀ i, integerForm (A i) (fun j => y (some j)) + (if strict i then y none else 0) ≤ b i) ∧
      (∀ j, -1 ≤ y (some j) ∧ y (some j) ≤ 1) ∧ 0 ≤ y none ∧ y none ≤ 1 := by
  simp [slackPolytope, halfspacePolytope, integerForm_apply, slackMatrix, slackRhs,
    Sum.forall, Prod.forall, Bool.forall_bool, Fintype.sum_option, and_assoc]
  constructor
  · rintro ⟨h, hbox, hs⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      specialize h i
      cases hi : strict i <;> simpa [hi, add_comm] using h
    · intro j
      specialize hbox j
      constructor <;> linarith [hbox.1, hbox.2]
    · exact hs
  · rintro ⟨h, hbox, hs⟩
    refine ⟨?_, ?_, hs⟩
    · intro i
      specialize h i
      cases hi : strict i <;> simpa [hi, add_comm] using h
    · intro j
      specialize hbox j
      constructor <;> linarith [hbox.1, hbox.2]

omit [Fintype I] [Fintype N] in
theorem slackMatrix_bound (A : Matrix I N ℤ) (strict : I → Bool) (B : ℕ)
    (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    ∀ i j, |slackMatrix A strict i j| ≤ B := by
  intro i j
  rcases i with i | (⟨k, upper⟩ | upper)
  · cases j with
    | none => cases hi : strict i <;> simp [slackMatrix, hi]
              exact_mod_cast hB
    | some j => exact hA i j
  · dsimp [slackMatrix]
    split_ifs <;> simp_all
  · dsimp [slackMatrix]
    split_ifs <;> simp_all

omit [Fintype I] in
theorem slackPolytope_compact (A : Matrix I N ℤ) (b : I → ℤ) (strict : I → Bool) :
    IsCompact (slackPolytope A b strict) := by
  have hc : IsClosed (slackPolytope A b strict) := by
    have he : slackPolytope A b strict = ⋂ i, {y | integerForm (slackMatrix A strict i) y ≤ (slackRhs b i : ℝ)} := by
      ext y; simp [slackPolytope, halfspacePolytope]
    rw [he]
    exact isClosed_iInter (fun i => isClosed_le (integerForm _).continuous continuous_const)
  apply (isCompact_Icc : IsCompact (Set.Icc (fun _ : Option N => (-1 : ℝ)) (fun _ => 1))).of_isClosed_subset hc
  intro y hy
  have h := (slackPolytope_mem A b strict y).mp hy
  constructor
  · intro j
    cases j with
    | none => change (-1 : ℝ) ≤ y none; linarith [h.2.2.1]
    | some j => exact (h.2.1 j).1
  · intro j
    cases j with
    | none => exact h.2.2.2
    | some j => exact (h.2.1 j).2

/-- A finite list of positive slacks admits a uniform positive slack, including
an empty list of strict inequalities. -/
theorem common_positive_slack (g : I → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ i, δ ≤ g i := by
  let v : Option I → ℝ := fun i => i.elim 1 g
  let δ := Finset.univ.inf' (Finset.univ_nonempty : (Finset.univ : Finset (Option I)).Nonempty) v
  have hδ : 0 < δ := (Finset.lt_inf'_iff (Finset.univ_nonempty : (Finset.univ : Finset (Option I)).Nonempty)).mpr (by
    intro i _
    cases i with
    | none => norm_num [v]
    | some i => exact hg i)
  refine ⟨δ, hδ, ?_, ?_⟩
  · exact Finset.inf'_le _ (Finset.mem_univ none)
  · intro i
    exact Finset.inf'_le _ (Finset.mem_univ (some i))

theorem slackPolytope_positive_feasible (A : Matrix I N ℤ) (b : I → ℤ) (strict : I → Bool)
    (x : N → ℝ) (hbox : ∀ j, -1 ≤ x j ∧ x j ≤ 1)
    (hx : ∀ i, if strict i then integerForm (A i) x < b i else integerForm (A i) x ≤ b i) :
    ∃ y ∈ slackPolytope A b strict, 0 < y none := by
  let g : I → ℝ := fun i => if strict i then (b i : ℝ) - integerForm (A i) x else 1
  have hg : ∀ i, 0 < g i := by
    intro i
    have hi := hx i
    cases hs : strict i <;> simp_all [g]
  obtain ⟨δ, hδ, hδ1, hgδ⟩ := common_positive_slack g hg
  let y : Option N → ℝ := fun j => j.elim δ x
  refine ⟨y, (slackPolytope_mem A b strict y).mpr ⟨?_, hbox, hδ.le, hδ1⟩, hδ⟩
  intro i
  have hi := hx i
  have hg' := hgδ i
  cases hs : strict i <;> simp_all [y, g]
  linarith

/-- Mixed strict/weak integer constraints, together with the cube [-1,1]^N,
have a bounded common-denominator rational realization whenever they have a
real realization. The denominator bound does not depend on the original real
point or its distance from the strict boundaries. -/
theorem bounded_strict_integer_realization (A : Matrix I N ℤ) (b : I → ℤ)
    (strict : I → Bool) (B : ℕ) (hB : 1 ≤ B) (hA : ∀ i j, |A i j| ≤ B)
    (x : N → ℝ) (hbox : ∀ j, -1 ≤ x j ∧ x j ≤ 1)
    (hx : ∀ i, if strict i then integerForm (A i) x < b i else integerForm (A i) x ≤ b i) :
    ∃ z : N → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) ∧
      (∀ i, if strict i then integerForm (A i) z < b i else integerForm (A i) z ≤ b i) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card N + 1).factorial *
        ((Fintype.card I + 2 * Fintype.card N + 2) * B ^ 2) ^ (Fintype.card N + 1) ∧
        ∃ p : N → ℤ, ∀ j, (q : ℝ) * z j = p j := by
  obtain ⟨y, hy, hypos⟩ := slackPolytope_positive_feasible A b strict x hbox hx
  obtain ⟨z, hz, hmax, q, hq, hqbound, p, hp⟩ := compact_integer_polytope_rational_maximizer
    (slackMatrix A strict) (slackRhs b) B (slackMatrix_bound A strict B hB hA)
    (ContinuousLinearMap.proj none) (slackPolytope_compact A b strict) ⟨y, hy⟩
  have hzpos : 0 < z none := lt_of_lt_of_le hypos (hmax y hy)
  have hzm := (slackPolytope_mem A b strict z).mp hz
  refine ⟨fun j => z (some j), hzm.2.1, ?_, q, hq, ?_, fun j => p (some j), fun j => hp (some j)⟩
  · intro i
    have hi := hzm.1 i
    cases hs : strict i <;> simp only [hs, Bool.false_eq_true, if_false, if_true, add_zero] at *
    · exact hi
    · linarith
  · simpa only [SlackRow, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool,
      Fintype.card_option, Nat.mul_comm (Fintype.card N) 2, Nat.add_assoc] using hqbound

/-- An explicit polynomial exponent, avoiding any implicit bit-complexity
claim. Here d is the augmented dimension and m the number of inequalities. -/
theorem denominator_bound_le_pow_two (d m b : ℕ) :
    d.factorial * (m * (2 ^ b) ^ 2) ^ d ≤ 2 ^ (d * (d + m + 2 * b)) := by
  have hd : d ≤ 2 ^ d := (Nat.lt_two_pow_self (n := d)).le
  have hm : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  calc
    _ ≤ (2 ^ d) ^ d * ((2 ^ m) * (2 ^ b) ^ 2) ^ d := by
      apply Nat.mul_le_mul
      · exact d.factorial_le_pow.trans (Nat.pow_le_pow_left hd d)
      · exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hm) d
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      congr 1
      ring

/-- A version directly bounding the common denominator by 2^L, where L is an
explicit polynomial in dimension, constraint count, and coefficient bits. -/
theorem bounded_strict_integer_realization_bits (A : Matrix I N ℤ) (b : I → ℤ)
    (strict : I → Bool) (bits : ℕ) (hA : ∀ i j, |A i j| ≤ (2 : ℕ) ^ bits)
    (x : N → ℝ) (hbox : ∀ j, -1 ≤ x j ∧ x j ≤ 1)
    (hx : ∀ i, if strict i then integerForm (A i) x < b i else integerForm (A i) x ≤ b i) :
    ∃ z : N → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) ∧
      (∀ i, if strict i then integerForm (A i) z < b i else integerForm (A i) z ≤ b i) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ ((Fintype.card N + 1) *
        ((Fintype.card N + 1) + (Fintype.card I + 2 * Fintype.card N + 2) + 2 * bits)) ∧
        ∃ p : N → ℤ, ∀ j, (q : ℝ) * z j = p j := by
  obtain ⟨z, hz, hsys, q, hq, hqb, p, hp⟩ := bounded_strict_integer_realization
    A b strict (2 ^ bits) (Nat.one_le_two_pow)
    (fun i j => by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hA i j) x hbox hx
  exact ⟨z, hz, hsys, q, hq, hqb.trans (denominator_bound_le_pow_two _ _ bits), p, hp⟩

end SmallCover
