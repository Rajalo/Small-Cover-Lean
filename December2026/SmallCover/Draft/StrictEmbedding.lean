import SmallCover.Draft.RationalSolid

/-! Strict perturbation and distinctness for every active vertex. The three ground vertices used in the injectivity proof exist even for a single hyperedge and a single class. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000
variable {N : Type} [Numbering N] (s : Finset N)
theorem moment_strict (u : N) (k : Fin 3) :
    0 ≤ moment (number s u) k ∧ moment (number s u) k < tagScale s := by
  obtain ⟨hl,hh⟩ := number_bound s u
  have bound (i : ℕ) (hi : i ≤ 6) : (number s u)^i < tagScale s := by
    unfold tagScale
    calc
      _ ≤ ((s.card:ℤ)+1)^i := pow_le_pow_left₀ hl (by omega) _
      _ ≤ ((s.card:ℤ)+1)^6 := pow_le_pow_right₀ (by omega) hi
      _ < _ := by linarith [show (0:ℤ) < ((s.card:ℤ)+1)^6 by positivity]
  fin_cases k <;> simp only [moment, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> constructor <;> first | exact pow_nonneg hl _ | exact hl | exact bound 2 (by decide) | exact bound 3 (by decide) | simpa using bound 1 (by decide)


theorem tag_strict {B : ℤ} (hb : 0 < B) (f : N → Space) (u : N) :
    ∀ k, |tagged s B (rounded B f) u k - f u k| < 1/(B:ℝ) := by
  intro k
  obtain ⟨hl,hu⟩ := moment_strict s u k
  have hd : (0:ℝ) < (tagScale s:ℝ) := by
    exact_mod_cast (show 0 < tagScale s by unfold tagScale; positivity)
  have bp : (0:ℝ) < B := by exact_mod_cast hb
  have lm : (0:ℝ) ≤ (moment (number s u) k:ℝ) := by exact_mod_cast hl
  have um : (moment (number s u) k:ℝ) < (tagScale s:ℝ) := by exact_mod_cast hu
  have a := mul_le_mul_of_nonneg_left (Int.floor_le ((B:ℝ)*f u k)) hd.le
  have b := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((B:ℝ)*f u k)) hd
  simp only [tagged,liftPoint,jitter,rounded,Int.cast_mul,Int.cast_add]
  rw [abs_lt,lt_sub_iff_add_lt,sub_lt_iff_lt_add]
  constructor
  · rw [lt_div_iff₀ (mul_pos bp hd)]
    rw [add_mul,neg_mul,← mul_assoc,one_div,inv_mul_cancel₀ bp.ne',one_mul]
    linarith
  rw [div_lt_iff₀ (mul_pos bp hd)]
  rw [add_mul,← mul_assoc,one_div,inv_mul_cancel₀ bp.ne',one_mul]
  linarith


open Node
variable {E V : Type} [Fintype E] (H : E → Class → V) (A : Finset Class) {ε : ℝ}
variable [Numbering (Node E V)]
theorem strict_embedding (hp : 0 < ε) (u : Node E V) (j : Fin 3) :
    |position H A ε u j - nominal ε u j| < ε/100 := by
  have hb := resolution_pos hp
  have hb' : (0:ℝ) < resolution ε := by exact_mod_cast hb
  have h := (div_le_iff₀ hp).mp (Int.le_ceil (100/ε))
  apply lt_of_lt_of_le (tag_strict (activeNodes H A) hb (nominal ε) u j)
  rw [div_le_iff₀ hb']
  unfold resolution
  linarith

omit [Numbering (Node E V)] in
theorem third_node [Nonempty E] (ha : A.Nonempty) (a b : Node E V) :
    ∃ z ∈ activeNodes H A, z ≠ a ∧ z ≠ b := by
  obtain ⟨c,hc⟩ := ha
  let e := Classical.choice (inferInstance : Nonempty E)
  have i := active_ends H A (.inl e)
  have t : tip e ∈ activeNodes H A := i.1
  have j : junction e ∈ activeNodes H A := i.2
  have r : remote c 0 ∈ activeNodes H A :=
    (active_ends H A (.inr (e,⟨c,hc⟩,0,3))).2
  by_contra! hn
  have h₁ := hn _ t
  have h₂ := hn _ j
  have h₃ := hn _ r
  by_cases ht : tip e = a
  · have k := h₂ (by rw [← ht]; simp)
    have q := h₃ (by rw [← ht]; simp)
    exact Node.noConfusion (k.trans q.symm)
  have k := h₁ ht
  by_cases hj : junction e = a
  · have q := h₃ (by rw [← hj]; simp)
    exact Node.noConfusion (k.trans q.symm)
  exact Node.noConfusion (k.trans (h₂ hj).symm)

theorem vertices_distinct [Nonempty E] (ha : A.Nonempty) (h : RangeOK A ε) :
    Set.InjOn (position H A ε) (↑(activeNodes H A)) := by
  intro a a₀ b b₀ eq
  by_contra ne
  obtain ⟨z,hz,za,zb⟩ := third_node H A ha a b
  obtain ⟨w,_,_,g⟩ := (position_margin H h).cut _ a₀ _ hz _ a₀ _ b₀ za (Ne.symm ne) zb.symm (Ne.symm ne)
  rw [← eq,vol_left,abs_zero,zero_mul] at g
  norm_num at g

end SmallCover.Draft.Stars
