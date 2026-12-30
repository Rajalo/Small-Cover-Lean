import SmallCover.Basic

/-! Finite probability distributions, without measurability assumptions. -/
noncomputable section
open scoped BigOperators Classical

namespace SmallCover.FiniteProbability

structure Distribution (α : Type*) [Fintype α] where
  mass : α → ℝ
  nonneg : ∀ a, 0 ≤ mass a
  total : ∑ a, mass a = 1

variable {α β I : Type*} [Fintype α] [Fintype β] [Fintype I] [DecidableEq I]

def expect (p : Distribution α) (f : α → ℝ) : ℝ := ∑ a, p.mass a * f a
def prob (p : Distribution α) (E : α → Prop) : ℝ :=
  expect p (fun a => if E a then 1 else 0)

theorem expect_nonneg (p : Distribution α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    0 ≤ expect p f := Finset.sum_nonneg fun a _ => mul_nonneg (p.nonneg a) (hf a)

theorem expect_mono (p : Distribution α) {f g : α → ℝ} (h : ∀ a, f a ≤ g a) :
    expect p f ≤ expect p g :=
  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (p.nonneg a)

theorem expect_const (p : Distribution α) (c : ℝ) : expect p (fun _ => c) = c := by
  simp only [expect, ← Finset.sum_mul, p.total, one_mul]

theorem expect_add (p : Distribution α) (f g : α → ℝ) :
    expect p (fun a => f a + g a) = expect p f + expect p g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_sub (p : Distribution α) (f g : α → ℝ) :
    expect p (fun a => f a - g a) = expect p f - expect p g := by
  simp only [expect, mul_sub, Finset.sum_sub_distrib]

theorem expect_mul_const (p : Distribution α) (f : α → ℝ) (c : ℝ) :
    expect p (fun a => f a * c) = expect p f * c := by
  simp only [expect, ← mul_assoc, Finset.sum_mul]

theorem expect_const_mul (p : Distribution α) (f : α → ℝ) (c : ℝ) :
    expect p (fun a => c * f a) = c * expect p f := by
  simpa only [mul_comm] using expect_mul_const p f c

omit [Fintype I] [DecidableEq I] in
theorem expect_sum (p : Distribution α) (T : Finset I) (f : I → α → ℝ) :
    expect p (fun a => ∑ i ∈ T, f i a) = ∑ i ∈ T, expect p (f i) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem prob_nonneg (p : Distribution α) (E : α → Prop) : 0 ≤ prob p E := by
  apply expect_nonneg
  intro a
  split_ifs <;> norm_num

theorem prob_le_one (p : Distribution α) (E : α → Prop) : prob p E ≤ 1 := by
  calc
    prob p E ≤ expect p (fun _ => 1) := expect_mono p fun a => by split_ifs <;> norm_num
    _ = 1 := expect_const p 1

theorem prob_true (p : Distribution α) : prob p (fun _ => True) = 1 := by
  simp only [prob, if_true, expect_const]

theorem prob_false (p : Distribution α) : prob p (fun _ => False) = 0 := by
  simp only [prob, if_false, expect_const]

theorem prob_mono (p : Distribution α) {E F : α → Prop} (h : ∀ a, E a → F a) :
    prob p E ≤ prob p F := by
  apply expect_mono
  intro a
  by_cases he : E a
  · simp [he, h a he]
  · simp only [if_neg he]
    split_ifs <;> norm_num

theorem prob_compl (p : Distribution α) (E : α → Prop) :
    prob p (fun a => ¬ E a) = 1 - prob p E := by
  calc
    _ = expect p (fun a => 1 - (if E a then (1 : ℝ) else 0)) := by
      unfold prob
      congr 1
      funext a
      by_cases he : E a <;> simp [he]
    _ = _ := by rw [expect_sub, expect_const]; rfl

omit [Fintype I] [DecidableEq I] in
theorem prob_union_bound (p : Distribution α) (T : Finset I) (E : I → α → Prop) :
    prob p (fun a => ∃ i ∈ T, E i a) ≤ ∑ i ∈ T, prob p (E i) := by
  unfold prob
  rw [← expect_sum]
  apply expect_mono
  intro a
  by_cases h : ∃ i ∈ T, E i a
  · simp only [if_pos h]
    obtain ⟨i, hi, he⟩ := h
    calc
      (1 : ℝ) = if E i a then 1 else 0 := by simp [he]
      _ ≤ ∑ j ∈ T, if E j a then (1 : ℝ) else 0 :=
        Finset.single_le_sum (f := fun j => if E j a then (1 : ℝ) else 0)
          (fun j _ => by by_cases hj : E j a <;> simp [hj]) hi
  · simp only [if_neg h]
    exact Finset.sum_nonneg (f := fun j => if E j a then (1 : ℝ) else 0)
      fun j _ => by by_cases hj : E j a <;> simp [hj]

theorem event_mul_le_expect (p : Distribution α) (E : α → Prop) (f : α → ℝ)
    (a : ℝ) (hf : ∀ x, 0 ≤ f x) (hE : ∀ x, E x → a ≤ f x) :
    a * prob p E ≤ expect p f := by
  rw [prob, ← expect_const_mul]
  apply expect_mono
  intro x
  by_cases h : E x
  · simpa [h] using hE x h
  · simpa [h] using hf x

def product (p : Distribution α) (q : Distribution β) : Distribution (α × β) where
  mass x := p.mass x.1 * q.mass x.2
  nonneg x := mul_nonneg (p.nonneg _) (q.nonneg _)
  total := by
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, q.total, mul_one, p.total]

theorem expect_product (p : Distribution α) (q : Distribution β) (f : α × β → ℝ) :
    expect (product p q) f = expect p (fun a => expect q (fun b => f (a, b))) := by
  simp only [expect, product, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem prob_product (p : Distribution α) (q : Distribution β) (E : α × β → Prop) :
    prob (product p q) E = expect p (fun a => prob q (fun b => E (a, b))) :=
  expect_product p q (fun x => if E x then 1 else 0)

theorem exists_not_of_prob_lt_one (p : Distribution α) (E : α → Prop)
    (h : prob p E < 1) : ∃ a, ¬ E a := by
  by_contra hn
  push_neg at hn
  have he : prob p E = 1 := by simp [prob, hn, expect_const]
  linarith

def pi (p : I → Distribution α) : Distribution (I → α) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum]
    simp only [Distribution.total, Finset.prod_const_one]

def iid (p : Distribution α) (I : Type*) [Fintype I] [DecidableEq I] : Distribution (I → α) :=
  pi (fun _ => p)

theorem expect_pi_product (p : I → Distribution α) (f : I → α → ℝ) :
    expect (pi p) (fun x => ∏ i, f i (x i)) = ∏ i, expect (p i) (f i) := by
  simp only [expect, pi, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : I) (a : α) => (p i).mass a * f i a)).symm

omit [DecidableEq I] in
theorem indicator_forall (E : I → Prop) :
    (if ∀ i, E i then (1 : ℝ) else 0) = ∏ i, if E i then 1 else 0 := by
  by_cases h : ∀ i, E i
  · simp [h]
  · have hn : ∃ i, ¬ E i := not_forall.mp h
    obtain ⟨i, hi⟩ := hn
    simp only [if_neg h]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem prob_pi_forall (p : I → Distribution α) (E : I → α → Prop) :
    prob (pi p) (fun x => ∀ i, E i (x i)) = ∏ i, prob (p i) (E i) := by
  calc
    _ = expect (pi p) (fun x => ∏ i, if E i (x i) then (1 : ℝ) else 0) := by
      unfold prob
      congr 1
      funext x
      by_cases h : ∀ i, E i (x i)
      · simp [h]
      · have hp : (∏ i, if E i (x i) then (1 : ℝ) else 0) = 0 := by
          obtain ⟨i, hi⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
        simp [h, hp]
    _ = _ := expect_pi_product p (fun i a => if E i a then 1 else 0)

theorem expect_equiv (p : Distribution α) (e : α ≃ α)
    (he : ∀ x, p.mass (e x) = p.mass x) (f : α → ℝ) :
    expect p (fun x => f (e x)) = expect p f := by
  unfold expect
  calc
    (∑ x, p.mass x * f (e x)) = ∑ x, p.mass (e x) * f (e x) := by simp only [he]
    _ = ∑ x, p.mass x * f x := e.sum_comp (fun x => p.mass x * f x)

theorem expect_comm (p : Distribution α) (q : Distribution β) (f : α → β → ℝ) :
    expect p (fun a => expect q (f a)) = expect q (fun b => expect p (fun a => f a b)) := by
  simp only [expect, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro a ha
  ring

def fairBit : Distribution Bool where
  mass _ := 1 / 2
  nonneg _ := by norm_num
  total := by simp

end SmallCover.FiniteProbability
