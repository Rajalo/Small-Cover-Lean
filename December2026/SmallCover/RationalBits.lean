import SmallCover.RationalWitness
import Mathlib.Data.Rat.Lemmas

/-! Bounds on rational description length, expressed by bounded numerator and
positive denominator representations. Reduction to lowest terms cannot enlarge
these bounds. Rational zero and inversion at zero are included. -/
open scoped BigOperators

namespace SmallCover

def RatBits (q : ℚ) (bits : ℕ) : Prop :=
  ∃ a d : ℤ, q = (a : ℚ)/d ∧ 1 ≤ d ∧ |a| ≤ (2 : ℤ)^bits ∧ d ≤ (2 : ℤ)^bits

theorem RatBits.mono {q : ℚ} {bits bits' : ℕ} (h : RatBits q bits) (hb : bits ≤ bits') :
    RatBits q bits' := by
  obtain ⟨a,d,he,hd,ha,hD⟩ := h
  have hp : (2 : ℤ)^bits ≤ 2^bits' := by gcongr; norm_num
  exact ⟨a,d,he,hd,ha.trans hp,hD.trans hp⟩

theorem ratBits_zero (bits : ℕ) : RatBits 0 bits := by
  have h : RatBits 0 0 := by refine ⟨0,1,?_⟩; norm_num
  exact h.mono (Nat.zero_le _)

theorem ratBits_one : RatBits 1 0 := by refine ⟨1,1,?_⟩; norm_num

theorem ratBits_two : RatBits 2 1 := by refine ⟨2,1,?_⟩; norm_num

theorem ratBits_integer (a : ℤ) (bits : ℕ) (ha : |a| ≤ (2 : ℤ)^bits) :
    RatBits (a : ℚ) bits := by
  refine ⟨a,1,by simp,le_rfl,ha,?_⟩
  exact one_le_pow₀ (by norm_num)

theorem ratBits_of_num_den (q : ℚ) (bits : ℕ)
    (hn : |q.num| ≤ (2 : ℤ)^bits) (hd : (q.den : ℤ) ≤ (2 : ℤ)^bits) : RatBits q bits :=
  ⟨q.num,q.den,q.num_div_den.symm,by exact_mod_cast q.den_pos,hn,hd⟩

theorem RatBits.num_den {q : ℚ} {bits : ℕ} (h : RatBits q bits) :
    |q.num| ≤ (2 : ℤ)^bits ∧ (q.den : ℤ) ≤ (2 : ℤ)^bits := by
  obtain ⟨a,d,he,hd,ha,hD⟩ := h
  have hd0 : d ≠ 0 := by omega
  obtain ⟨c,hcA,hcD⟩ := Rat.num_den_mk hd0 (he.trans (Rat.divInt_eq_div a d).symm)
  have hden : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hc : 1 ≤ c := by nlinarith
  constructor
  · have heA : |a| = c*|q.num| := by rw [hcA,abs_mul,abs_of_nonneg (by omega : 0 ≤ c)]
    nlinarith [abs_nonneg q.num]
  · nlinarith

theorem RatBits.neg {q : ℚ} {bits : ℕ} (h : RatBits q bits) : RatBits (-q) bits := by
  obtain ⟨a,d,rfl,hd,ha,hD⟩ := h
  refine ⟨-a,d,by push_cast; ring,hd,?_,hD⟩
  simpa using ha

theorem RatBits.mul {q r : ℚ} {u v : ℕ} (hq : RatBits q u) (hr : RatBits r v) :
    RatBits (q*r) (u+v) := by
  obtain ⟨a,d,rfl,hd,ha,hD⟩ := hq
  obtain ⟨b,e,rfl,he,hb,hE⟩ := hr
  refine ⟨a*b,d*e,by push_cast; ring,by nlinarith,?_,?_⟩
  · rw [abs_mul,pow_add]
    exact mul_le_mul ha hb (abs_nonneg _) (by positivity)
  · rw [pow_add]
    exact mul_le_mul hD hE (by omega) (by positivity)

theorem RatBits.add {q r : ℚ} {u v : ℕ} (hq : RatBits q u) (hr : RatBits r v) :
    RatBits (q+r) (u+v+1) := by
  obtain ⟨a,d,rfl,hd,ha,hD⟩ := hq
  obtain ⟨b,e,rfl,he,hb,hE⟩ := hr
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have heQ : (e : ℚ) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  refine ⟨a*e+b*d,d*e,by push_cast; field_simp,by nlinarith,?_,?_⟩
  · have h1 : |a*e| ≤ (2 : ℤ)^u*2^v := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ e)]
      exact mul_le_mul ha hE (by omega) (by positivity)
    have h2 : |b*d| ≤ (2 : ℤ)^u*2^v := by
      rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ d),mul_comm]
      exact mul_le_mul hD hb (abs_nonneg _) (by positivity)
    rw [pow_add,pow_one,pow_add]
    linarith [abs_add (a*e) (b*d)]
  · have h : d*e ≤ (2 : ℤ)^u*2^v :=
      mul_le_mul hD hE (by omega) (by positivity)
    rw [pow_add,pow_one,pow_add]
    nlinarith [pow_pos (by norm_num : (0 : ℤ)<2) u,pow_pos (by norm_num : (0 : ℤ)<2) v]

theorem RatBits.sub {q r : ℚ} {u v : ℕ} (hq : RatBits q u) (hr : RatBits r v) :
    RatBits (q-r) (u+v+1) := by simpa only [sub_eq_add_neg] using hq.add hr.neg

theorem RatBits.inv {q : ℚ} {bits : ℕ} (h : RatBits q bits) : RatBits q⁻¹ bits := by
  obtain ⟨a,d,rfl,hd,ha,hD⟩ := h
  by_cases h0 : a = 0
  · simpa [h0] using ratBits_zero bits
  · by_cases hp : 0 < a
    · refine ⟨d,a,by simp,by omega,?_,?_⟩
      · simpa [abs_of_nonneg (by omega : 0 ≤ d)] using hD
      · simpa [abs_of_pos hp] using ha
    · have hn : a < 0 := by omega
      refine ⟨-d,-a,by simp,by omega,?_,?_⟩
      · simpa [abs_of_nonneg (by omega : 0 ≤ d)] using hD
      · simpa [abs_of_neg hn] using ha

theorem RatBits.div {q r : ℚ} {u v : ℕ} (hq : RatBits q u) (hr : RatBits r v) :
    RatBits (q/r) (u+v) := by simpa only [div_eq_mul_inv] using hq.mul hr.inv

theorem ratBits_sum {I : Type*} (S : Finset I) (q : I → ℚ) (bits : ℕ)
    (h : ∀ i ∈ S, RatBits (q i) bits) : RatBits (∑ i ∈ S,q i) (S.card*(bits+1)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using ratBits_zero 0
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_not_mem hi]
    have hs := (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))
    convert hs using 1
    ring

end SmallCover
