import SmallCover.SamplingMoments

/-! Pairwise random swaps implement double sampling. All sampling laws and
fixed-trace miss bounds are proved from finite products. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover.FiniteProbability

variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

def flipPairs (b : I → Bool) (x : (I → α) × (I → α)) : (I → α) × (I → α) :=
  (fun i => if b i then x.2 i else x.1 i,
   fun i => if b i then x.1 i else x.2 i)

omit [Fintype α] [Fintype I] [DecidableEq I] in
theorem flipPairs_involutive (b : I → Bool) : Function.Involutive (flipPairs (α := α) b) := by
  intro x
  apply Prod.ext <;> funext i <;> cases hb : b i <;> simp [flipPairs, hb]

def flipEquiv (b : I → Bool) : ((I → α) × (I → α)) ≃ ((I → α) × (I → α)) where
  toFun := flipPairs b
  invFun := flipPairs b
  left_inv := flipPairs_involutive b
  right_inv := flipPairs_involutive b

theorem pair_mass_invariant (p : Distribution α) (b : I → Bool)
    (x : (I → α) × (I → α)) :
    (product (iid p I) (iid p I)).mass (flipEquiv b x) =
      (product (iid p I) (iid p I)).mass x := by
  change (∏ i, p.mass (if b i then x.2 i else x.1 i)) *
      (∏ i, p.mass (if b i then x.1 i else x.2 i)) =
      (∏ i, p.mass (x.1 i)) * (∏ i, p.mass (x.2 i))
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  cases hb : b i <;> simp [hb, mul_comm]

theorem prob_pair_flip (p : Distribution α) (b : I → Bool)
    (E : ((I → α) × (I → α)) → Prop) :
    prob (product (iid p I) (iid p I)) (fun x => E (flipPairs b x)) =
      prob (product (iid p I) (iid p I)) E := by
  exact expect_equiv (product (iid p I) (iid p I)) (flipEquiv b)
    (pair_mass_invariant p b) (fun x => if E x then 1 else 0)

theorem pair_resampling (p : Distribution α) (E : ((I → α) × (I → α)) → Prop) :
    prob (product (iid p I) (iid p I)) E =
      expect (product (iid p I) (iid p I))
        (fun x => prob (iid fairBit I) (fun b => E (flipPairs b x))) := by
  calc
    _ = expect (iid fairBit I) (fun b =>
        prob (product (iid p I) (iid p I)) (fun x => E (flipPairs b x))) := by
      simp only [prob_pair_flip, expect_const]
    _ = _ := expect_comm (iid fairBit I) (product (iid p I) (iid p I))
      (fun b x => if E (flipPairs b x) then 1 else 0)

def MissTrace (T : Finset (I × Bool)) (b : I → Bool) : Prop := ∀ i, (i, b i) ∉ T

theorem pair_miss_bound (E : Bool → Prop) :
    prob fairBit (fun b => ¬ E b) ≤
      Real.exp (-((if E false then (1 : ℝ) else 0) + (if E true then 1 else 0)) / 2) := by
  by_cases hf : E false <;> by_cases ht : E true
  all_goals simp [prob, expect, fairBit, hf, ht]
  all_goals nlinarith [Real.add_one_le_exp (-(1 : ℝ) / 2), Real.exp_pos (-1)]

theorem trace_card_pairs (T : Finset (I × Bool)) :
    (T.card : ℝ) = ∑ i, ((if (i, false) ∈ T then (1 : ℝ) else 0) +
      (if (i, true) ∈ T then 1 else 0)) := by
  calc
    (T.card : ℝ) = ∑ z : I × Bool, if z ∈ T then (1 : ℝ) else 0 := by simp
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hf : (i, false) ∈ T <;> by_cases ht : (i, true) ∈ T <;> simp [hf, ht]

theorem fixed_trace_miss (T : Finset (I × Bool)) :
    prob (iid fairBit I) (MissTrace T) ≤ Real.exp (-(T.card : ℝ) / 2) := by
  unfold MissTrace iid
  rw [prob_pi_forall (fun _ : I => fairBit) (fun i b => (i, b) ∉ T)]
  calc
    (∏ i, prob fairBit (fun b => (i, b) ∉ T)) ≤
        ∏ i, Real.exp (-((if (i, false) ∈ T then (1 : ℝ) else 0) +
          (if (i, true) ∈ T then 1 else 0)) / 2) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact prob_nonneg _ _
      · intro i hi
        by_cases hf : (i, false) ∈ T <;> by_cases ht : (i, true) ∈ T
        all_goals simpa [hf, ht] using pair_miss_bound (fun b => (i, b) ∈ T)
    _ = Real.exp (-(T.card : ℝ) / 2) := by
      rw [← Real.exp_sum, trace_card_pairs]
      congr 1
      simp only [div_eq_mul_inv]
      rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]

end SmallCover.FiniteProbability
