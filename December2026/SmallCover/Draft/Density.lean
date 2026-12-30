import SmallCover.FiniteProbability
/-! Section 7. Exact sampling calculation for bounded-depth minor density.
The geometric input is an explicit sparsity inequality on the surviving
edges for *every* retained subfamily. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Density
open SmallCover.FiniteProbability

def chance (b : ℕ) : ℝ := 1 / ((b : ℝ)+1)
theorem pos (b : ℕ) : 0 < chance b := by unfold chance; positivity
theorem le_one (b : ℕ) : chance b ≤ 1 := by
  unfold chance
  exact one_div_le_one_div_of_le (by norm_num) (show (1:ℝ) ≤ b+1 by simp) |>.trans (by norm_num)

def coin (b : ℕ) : Distribution Bool where
  mass t := if t then chance b else 1-chance b
  nonneg t := by cases t <;> simp [sub_nonneg.mpr (le_one b),(pos b).le]
  total := by simp [Fintype.sum_bool]

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

def Event (A B : Finset V) (f : V → Bool) :=
  ∀ v, (v ∈ A → f v = true) ∧ (v ∈ B → f v = false)

theorem event_prob (b : ℕ) (A B : Finset V) (dis : Disjoint A B) :
    prob (iid (coin b) V) (Event A B) = chance b ^ A.card * (1-chance b)^B.card := by
  let T (v : V) (t : Bool) := (v ∈ A → t = true) ∧ (v ∈ B → t = false)
  have point (v : V) : prob (coin b) (T v) =
      (if v ∈ A then chance b else 1) * (if v ∈ B then 1-chance b else 1) := by
    by_cases ha : v ∈ A
    · have hb := Finset.disjoint_left.mp dis ha
      simp [T,ha,hb,prob,expect,coin,Fintype.sum_bool]
    by_cases hb : v ∈ B <;> simp [T,ha,hb,prob,expect,coin,Fintype.sum_bool]
  change prob (pi fun _ : V => coin b) (fun x => ∀ v, T v (x v)) = _
  rw [prob_pi_forall]
  simp only [point, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem,Finset.prod_ite_mem]
  simp

theorem survival (b : ℕ) : 1 / Real.exp 1 ≤ (1 - chance b)^b := by
  by_cases hz : b = 0
  · rw [hz,pow_zero,div_le_iff₀ (Real.exp_pos 1)]
    linarith [Real.add_one_le_exp 1]
  have hb : (0:ℝ) < b := by positivity
  have h : 1 ≤ (1 - chance b) * Real.exp (1/(b:ℝ)) := by
    have he : (1-chance b) * (1/(b:ℝ)+1) = 1 := by
      unfold chance
      field_simp
      ring
    exact he.ge.trans (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _)
      (sub_nonneg.mpr (le_one b)))
  have hh := one_le_pow₀ h (n := b)
  rw [mul_pow, ← Real.exp_nat_mul,mul_one_div_cancel hb.ne'] at hh
  exact (div_le_iff₀ (Real.exp_pos _)).mpr hh

theorem expected_count {J : Type*} [Fintype J] (b : ℕ)
    (A B : J → Finset V) (h : ∀ j, Disjoint (A j) (B j)) :
    expect (iid (coin b) V) (fun f =>
      ((Finset.univ.filter fun j => Event (A j) (B j) f).card : ℝ)) =
      ∑ j, chance b ^ (A j).card * (1-chance b)^(B j).card := by
  have ee (f : V → Bool) :
      ((Finset.univ.filter fun j => Event (A j) (B j) f).card : ℝ) =
        ∑ j, if Event (A j) (B j) f then (1:ℝ) else 0 :=
    (Finset.sum_boole _ _).symm
  simp_rw [ee]
  rw [expect_sum _ _ (fun j f => if Event (A j) (B j) f then (1:ℝ) else 0)]
  exact Finset.sum_congr rfl fun j _ => event_prob b _ _ (h j)

/-- A records the two ends of an edge and B the other branch sets
met by its chosen witnesses. For the draft use b = (2r+1)d. -/
theorem minor_density (b : ℕ) (A B : E → Finset V)
    (two : ∀ e, (A e).card = 2) (small : ∀ e, (B e).card ≤ b)
    (dis : ∀ e, Disjoint (A e) (B e))
    (sparse : ∀ f : V → Bool,
      (Finset.univ.filter fun e => Event (A e) (B e) f).card ≤
        3 * (Finset.univ.filter fun v => f v = true).card) :
    (Fintype.card E : ℝ) ≤ 3 * Real.exp 1 * ((b:ℝ)+1) * Fintype.card V := by
  have h := expect_mono (iid (coin b) V)
    (f := fun f => ((Finset.univ.filter fun e => Event (A e) (B e) f).card : ℝ))
    (g := fun f => 3 * ((Finset.univ.filter fun v => f v = true).card : ℝ))
    (fun f => by dsimp only; exact_mod_cast sparse f)
  have he (v : V) (f : V → Bool) : Event {v} ∅ f ↔ f v = true := by simp [Event]
  have hV := expected_count b (fun v : V => ({v} : Finset V)) (fun _ => ∅)
    (fun v => by simp)
  simp only [he,Finset.card_singleton,Finset.card_empty,pow_one,pow_zero,mul_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hV
  rw [expected_count _ _ _ dis,expect_const_mul,hV] at h
  have lower : (Fintype.card E : ℝ) * (chance b ^ 2 * (1 / Real.exp 1)) ≤
      3 * ((Fintype.card V : ℝ) * chance b) := by
    apply le_trans _ h
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro e _
    rw [two e]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (survival b).trans (pow_le_pow_of_le_one (sub_nonneg.mpr (le_one b))
      (by linarith [pos b]) (small e))
  unfold chance at lower
  have hp := Real.exp_pos 1
  have hpos : (0:ℝ) < (b:ℝ) + 1 := by positivity
  field_simp at lower
  try rw [div_le_div_iff₀ (by positivity) hpos] at lower
  try apply le_of_mul_le_mul_right _ hpos
  linarith

omit [Fintype V] in
theorem blockers (r d : ℕ) (T : Finset ℕ) (W : ℕ → Finset V)
    (len : T.card ≤ 2*r+1) (rank : ∀ i ∈ T, (W i).card ≤ d) :
    (T.biUnion W).card ≤ (2*r+1)*d := by
  calc
    _ ≤ ∑ i ∈ T, (W i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ T, d := Finset.sum_le_sum rank
    _ = T.card*d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ len
end SmallCover.Draft.Density
