import SmallCover.Imports
/-! The two-dimensional shifting argument. Costs count repetitions.
The argument treats optimal jobs by their actual containing boxes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Shifts
variable {M : ℕ}

def line (s : Fin M) (i : ℤ) : ℤ := s.val+i*M
def crosses (a : ℝ) (s : Fin M) := ∃ i : ℤ, a < line s i ∧ (line s i : ℝ) < a+1
def meets (a : ℝ) (s : Fin M) (i : ℤ) :=
  (line s i : ℝ) < a+1 ∧ a < (line s i : ℝ)+M
def charge (a : ℝ) (s : Fin M) : ℝ := 1 + if crosses a s then 1 else 0

theorem unique (a : ℝ) {s t : Fin M} (h : crosses a s) (g : crosses a t) : s = t := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj'⟩ := g
  have h₁ : line s i < line t j + 1 := by
    have h' : (line s i : ℝ) < (line t j : ℝ)+1 := by linarith
    exact_mod_cast h'
  have h₂ : line t j < line s i + 1 := by
    have h' : (line t j : ℝ) < (line s i : ℝ)+1 := by linarith
    exact_mod_cast h'
  have eq : line s i = line t j := by omega
  unfold line at eq
  have hm : 0 ≤ (M:ℤ) := by omega
  rcases lt_trichotomy i j with h|h|h
  · have hmul := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hm
    rw [add_mul,one_mul] at hmul
    omega
  · subst j
    omega
  · have hmul := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hm
    rw [add_mul,one_mul] at hmul
    omega

theorem pair {a : ℝ} {s : Fin M} {i j : ℤ}
    (hi : meets a s i) (hj : meets a s j) (h : i < j) :
    crosses a s ∧ j = i+1 := by
  have hm : 1 ≤ (M:ℤ) := by have := s.isLt; omega
  have dist : (line s i : ℝ) + M ≤ line s j := by
    have h' : line s i + (M:ℤ) ≤ line s j := by
      unfold line
      linarith [mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) (by omega : (0:ℤ) ≤ M)]
    exact_mod_cast h'
  refine ⟨⟨j,hi.2.trans_le dist,hj.1⟩,?_⟩
  by_contra bad
  have hg : i+2 ≤ j := by omega
  have h' : line s i + (M:ℤ) + 1 ≤ line s j := by
    unfold line
    linarith [mul_le_mul_of_nonneg_right hg (by omega : (0:ℤ) ≤ M)]
  have h'' : (line s i : ℝ) + M + 1 ≤ line s j := by exact_mod_cast h'
  linarith [hi.2,hj.1]

theorem columns (a : ℝ) (s : Fin M) (W : Finset ℤ) (hw : ∀ i ∈ W, meets a s i) :
    (W.card : ℝ) ≤ charge a s := by
  by_cases ht : crosses a s
  · simp only [charge,if_pos ht]
    by_cases hn : W.Nonempty
    · let m := W.min' hn
      have hm : m ∈ W := Finset.min'_mem _ _
      have sub : W ⊆ {m,m+1} := by
        intro j hj
        rcases (Finset.min'_le W j hj).eq_or_lt with he|lt
        · exact Finset.mem_insert.mpr (Or.inl he.symm)
        · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
            (pair (hw m hm) (hw j hj) lt).2))
      have h : W.card ≤ 1+1 := (Finset.card_le_card sub).trans
        ((Finset.card_insert_le _ _).trans (by simp))
      exact_mod_cast h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hn]; simp
  · have h : W.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj =>
      le_antisymm (le_of_not_gt fun g => ht (pair (hw j hj) (hw i hi) g).1)
        (le_of_not_gt fun g => ht (pair (hw i hi) (hw j hj) g).1)
    simp only [charge,if_neg ht,add_zero]
    exact_mod_cast h

theorem sum_charge (a : ℝ) :
    ∑ s : Fin M, charge a s ≤ (M:ℝ)+1 := by
  have h : (Finset.univ.filter (crosses a : Fin M → Prop)).card ≤ 1 :=
    Finset.card_le_one.mpr fun _ hi _ hj => unique a (Finset.mem_filter.mp hi).2
      (Finset.mem_filter.mp hj).2
  simp only [charge, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,mul_one,Finset.sum_boole]
  exact add_le_add_left (by exact_mod_cast h) _

theorem factor {η m : ℝ} (hp : 0 < η) (hle : η ≤ 1) (hm : 8 ≤ η*m) :
    (1+η/4)*(m+1)^2 ≤ (1+η)*m^2 := by
  have hm' : 8 ≤ m := by
    have : 0 < m := pos_of_mul_pos_right (by linarith : 0 < η*m) hp.le
    nlinarith
  have h₁ := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ m)
  have h₂ := mul_le_mul_of_nonneg_right hle (by linarith : 0 ≤ 2*m+1)
  nlinarith

theorem charge_nonneg (a : ℝ) (s : Fin M) : 0 ≤ charge a s := by
  unfold charge
  split <;> norm_num

/-- Costs can be arbitrary, subject to the local comparisons with unit
benchmark jobs. The minimization is over all M² pairs of shifts. -/
theorem average {J : Type*} [Fintype J] (x y : J → ℝ) (cost : Fin M × Fin M → ℕ)
    {η : ℝ} (hp : 0 < η) (hle : η ≤ 1) (hm : 8 ≤ η*M)
    (hc : ∀ s, (cost s : ℝ) ≤ (1+η/4) * ∑ j, charge (x j) s.1 * charge (y j) s.2) :
    ∃ s, (cost s : ℝ) ≤ (1+η)*Fintype.card J := by
  have hm' : 0 < M := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  letI : NeZero M := ⟨hm'.ne'⟩
  have per (j : J) : (∑ s : Fin M × Fin M, charge (x j) s.1 * charge (y j) s.2) ≤
      ((M : ℝ)+1)^2 := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← Finset.sum_mul]
    rw [sq]
    exact mul_le_mul (sum_charge _) (sum_charge _)
      (Finset.sum_nonneg fun _ _ => charge_nonneg _ _) (by positivity)
  have hsum : (∑ s, (cost s : ℝ)) ≤ (1+η/4) * ∑ _j : J, ((M:ℝ)+1)^2 := by
    apply le_trans (Finset.sum_le_sum (fun s _ => hc s))
    rw [← Finset.mul_sum,Finset.sum_comm]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => per j) (by positivity)
  by_contra! h
  have hstrict := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => h s)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul] at hstrict hsum
  nlinarith [mul_le_mul_of_nonneg_right (factor hp hle hm)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))]
end SmallCover.Draft.Shifts
