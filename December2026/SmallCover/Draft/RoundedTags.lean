import SmallCover.Draft.MomentTags

/-! Rounding before perturbation gives a common rational lattice for arbitrary real target coordinates. The displacement is at most one lattice step before the integer refinement. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {N : Type} [Numbering N] (s : Finset N)
theorem moment_bounds (u : N) (k : Fin 3) :
    0 ≤ moment (number s u) k ∧ moment (number s u) k ≤ tagScale s := by
  obtain ⟨hl,hh⟩ := number_bound s u
  have bound (i : ℕ) (hi : i ≤ 6) : (number s u)^i ≤ tagScale s := by
    unfold tagScale
    calc
      _ ≤ ((s.card:ℤ)+1)^i := pow_le_pow_left₀ hl (by omega) _
      _ ≤ ((s.card:ℤ)+1)^6 := pow_le_pow_right₀ (by omega) hi
      _ ≤ _ := by linarith [show (0:ℤ) ≤ ((s.card:ℤ)+1)^6 by positivity]
  fin_cases k <;> simp only [moment, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two] <;> constructor <;> first | exact pow_nonneg hl _ | exact hl | exact bound 2 (by decide) | exact bound 3 (by decide) | simpa using bound 1 (by decide)

def rounded (B : ℤ) (f : N → Space) (u : N) : TripleZ := fun k => ⌊(B:ℝ) * f u k⌋

theorem tag_near {B : ℤ} (hb : 0 < B) (f : N → Space) (u : N) :
    near (1/(B:ℝ)) (tagged s B (rounded B f) u) (f u) := by
  intro k
  obtain ⟨hl,hu⟩ := moment_bounds s u k
  have hd : (0:ℝ) < (tagScale s:ℝ) := by
    exact_mod_cast (show 0 < tagScale s by unfold tagScale; positivity)
  have bp : (0:ℝ) < B := by exact_mod_cast hb
  have lm : (0:ℝ) ≤ (moment (number s u) k:ℝ) := by exact_mod_cast hl
  have um : (moment (number s u) k:ℝ) ≤ (tagScale s:ℝ) := by exact_mod_cast hu
  have a := mul_le_mul_of_nonneg_left (Int.floor_le ((B:ℝ)*f u k)) hd.le
  have b := mul_lt_mul_of_pos_left (Int.lt_floor_add_one ((B:ℝ)*f u k)) hd
  simp only [tagged,liftPoint,jitter,rounded,Int.cast_mul,Int.cast_add]
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add]
  constructor
  · rw [le_div_iff₀ (mul_pos bp hd)]
    rw [add_mul,neg_mul,← mul_assoc,one_div,inv_mul_cancel₀ bp.ne',one_mul]
    linarith
  rw [div_le_iff₀ (mul_pos bp hd)]
  rw [add_mul,← mul_assoc,one_div,inv_mul_cancel₀ bp.ne',one_mul]
  linarith

end SmallCover.Draft.Stars
