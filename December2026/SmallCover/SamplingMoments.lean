import SmallCover.FiniteProbability

/-! An elementary exponential-moment proof of the ghost-sample estimate.
We use threshold epsilon*s/4, changing only absolute constants in the net bound. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover.FiniteProbability

variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

def hits (E : α → Prop) (x : I → α) : ℝ := ∑ i, if E (x i) then 1 else 0

theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  apply (div_le_iff₀ (Real.exp_pos 1)).mpr
  linarith [Real.add_one_le_exp 1]

theorem one_trial_moment (p : Distribution α) (E : α → Prop) :
    expect p (fun a => Real.exp (-(if E a then 1 else 0))) ≤
      Real.exp (-(prob p E) / 2) := by
  have hpoint (a : α) : Real.exp (-(if E a then 1 else 0)) ≤
      1 - (if E a then (1 : ℝ) else 0) * (1 / 2) := by
    by_cases h : E a
    · norm_num [h]
      exact exp_neg_one_le_half
    · simp [h]
  calc
    _ ≤ expect p (fun a => 1 - (if E a then (1 : ℝ) else 0) * (1 / 2)) :=
      expect_mono p hpoint
    _ = 1 - prob p E / 2 := by
      rw [expect_sub, expect_const, expect_mul_const]
      unfold prob
      ring
    _ ≤ Real.exp (-(prob p E) / 2) := by
      linarith [Real.add_one_le_exp (-(prob p E) / 2)]

omit [Fintype α] [DecidableEq I] in
theorem exp_neg_hits (E : α → Prop) (x : I → α) :
    Real.exp (-hits E x) = ∏ i, Real.exp (-(if E (x i) then 1 else 0)) := by
  have he : -hits E x = ∑ i, -(if E (x i) then (1 : ℝ) else 0) := by
    simp only [hits, Finset.sum_neg_distrib]
  rw [he, Real.exp_sum]

theorem hits_moment (p : Distribution α) (E : α → Prop) :
    expect (iid p I) (fun x => Real.exp (-hits E x)) ≤
      Real.exp (-(prob p E) * Fintype.card I / 2) := by
  have he := funext (exp_neg_hits (I := I) E)
  rw [he]
  unfold iid
  rw [expect_pi_product (fun _ : I => p)
    (fun _ (a : α) => Real.exp (-(if E a then 1 else 0)))]
  calc
    (∏ i : I, expect p (fun a => Real.exp (-(if E a then 1 else 0)))) ≤
        ∏ _i : I, Real.exp (-(prob p E) / 2) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact expect_nonneg p fun a => (Real.exp_pos _).le
      · intro i hi
        exact one_trial_moment p E
    _ = Real.exp (-(prob p E) * Fintype.card I / 2) := by
      rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      congr 1
      ring

theorem ghost_lower_tail (p : Distribution α) (E : α → Prop)
    (ε : ℝ) (hheavy : ε ≤ prob p E) :
    prob (iid p I) (fun x => hits E x < ε * Fintype.card I / 4) ≤
      Real.exp (-ε * Fintype.card I / 4) := by
  let m : ℝ := ε * Fintype.card I
  have hmarkov := event_mul_le_expect (iid p I)
    (fun x => hits E x < m / 4) (fun x => Real.exp (-hits E x))
    (Real.exp (-m / 4)) (fun x => (Real.exp_pos _).le)
    (fun x hx => Real.exp_le_exp.mpr (by linarith))
  have hmoment := hits_moment (I := I) p E
  have hm : Real.exp (-(prob p E) * Fintype.card I / 2) ≤ Real.exp (-m / 2) := by
    apply Real.exp_le_exp.mpr
    dsimp [m]
    nlinarith [mul_le_mul_of_nonneg_right hheavy (Nat.cast_nonneg (Fintype.card I) :
      (0 : ℝ) ≤ Fintype.card I)]
  have hexp : Real.exp (-m / 2) = Real.exp (-m / 4) * Real.exp (-m / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h := hmarkov.trans (hmoment.trans hm)
  rw [hexp] at h
  have hh := (mul_le_mul_left (Real.exp_pos (-m / 4))).mp h
  simpa only [m, neg_mul] using hh

theorem ghost_success (p : Distribution α) (E : α → Prop)
    (ε : ℝ) (hheavy : ε ≤ prob p E) (hsize : 4 ≤ ε * Fintype.card I) :
    (1 : ℝ) / 2 ≤ prob (iid p I) (fun x => ε * Fintype.card I / 4 ≤ hits E x) := by
  have htail := ghost_lower_tail (I := I) p E ε hheavy
  have hexp : Real.exp (-ε * Fintype.card I / 4) ≤ 1 / 2 := by
    exact (Real.exp_le_exp.mpr (by linarith : -ε * Fintype.card I / 4 ≤ -1)).trans
      exp_neg_one_le_half
  have hcomp := prob_compl (iid p I) (fun x => hits E x < ε * Fintype.card I / 4)
  simp only [not_lt] at hcomp
  linarith

end SmallCover.FiniteProbability
