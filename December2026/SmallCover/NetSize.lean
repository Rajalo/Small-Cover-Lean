import SmallCover.Basic

/-! Explicit sample-size arithmetic for a cubic trace bound. Constants are
deliberately generous; all logarithmic factors are additive. -/
noncomputable section

namespace SmallCover

def netLog (C n k : ℕ) : ℝ :=
  Real.log ((C : ℝ) + 1) + Real.log ((n : ℝ) + 2) + Real.log ((k : ℝ) + 1) + 8

def netSize (C n k : ℕ) : ℕ := ⌈256 * (k : ℝ) * netLog C n k⌉₊

theorem netLog_lower (C n k : ℕ) : 8 ≤ netLog C n k := by
  have hc := Real.log_nonneg (show (1 : ℝ) ≤ (C : ℝ) + 1 by exact le_add_of_nonneg_left (Nat.cast_nonneg C))
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by
    linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n])
  have hk := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 1 by exact le_add_of_nonneg_left (Nat.cast_nonneg k))
  unfold netLog
  linarith

theorem netSize_lower (C n k : ℕ) : 256 * (k : ℝ) * netLog C n k ≤ netSize C n k :=
  Nat.le_ceil _

theorem netSize_upper (C n k : ℕ) :
    (netSize C n k : ℝ) ≤ 256 * (k : ℝ) * netLog C n k + 1 := by
  apply (Nat.ceil_lt_add_one _).le
  exact mul_nonneg (by positivity) (le_trans (by norm_num) (netLog_lower C n k))

theorem log_scaled_le (x r : ℝ) (hx : 0 < x) (hr : 0 < r) :
    Real.log x ≤ x / r + Real.log r - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hr)
  rw [Real.log_div hx.ne' hr.ne'] at h
  linarith

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

theorem log_sample_scale (k s : ℕ) (hk : 0 < k) :
    Real.log (2 * (s : ℝ) + 1) ≤
      (s : ℝ) / (64 * k) + Real.log ((k : ℝ) + 1) + 7 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hden : 0 < 128 * (k : ℝ) := by positivity
  have hl := log_scaled_le (2 * (s : ℝ) + 1) (128 * k) (by positivity) hden
  have hcancel : ((s : ℝ) / (64 * k)) * (128 * k) = 2 * s := by
    field_simp
    ring
  have hdiv : (2 * (s : ℝ) + 1) / (128 * k) ≤ (s : ℝ) / (64 * k) + 1 :=
    (div_le_iff₀ hden).mpr (by nlinarith)
  have hlogk : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 1) :=
    Real.log_le_log hkR (by linarith)
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
  have hlog128 : Real.log (128 * (k : ℝ)) ≤ 7 + Real.log ((k : ℝ) + 1) := by
    rw [Real.log_mul (by norm_num) hkR.ne', h128]
    linarith [log_two_le_one]
  linarith

theorem cubic_tail_le_half (C n k s : ℕ) (hC : 0 < C) (hk : 0 < k)
    (hs : 256 * (k : ℝ) * netLog C n k ≤ s) :
    2 * (C : ℝ) * ((n : ℝ) + 2 * s + 1) ^ 3 *
      Real.exp (-(s : ℝ) / (16 * k)) ≤ 1 / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hCR : (0 : ℝ) < C := by exact_mod_cast hC
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hc := Real.log_nonneg (show (1 : ℝ) ≤ (C : ℝ) + 1 by linarith)
  have hn := Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) + 2 by linarith)
  have hklog := Real.log_nonneg (show (1 : ℝ) ≤ (k : ℝ) + 1 by linarith)
  have hquot : 4 * netLog C n k ≤ (s : ℝ) / (64 * k) :=
    (le_div_iff₀ (by positivity : (0 : ℝ) < 64 * k)).mpr (by nlinarith [hs])
  have hsample := log_sample_scale k s hk
  have hbase : (0 : ℝ) < (n : ℝ) + 2 * s + 1 := by positivity
  have hmult : (n : ℝ) + 2 * s + 1 ≤ ((n : ℝ) + 2) * (2 * s + 1) := by
    nlinarith [mul_nonneg hnR hsR]
  have hlogbase : Real.log ((n : ℝ) + 2 * s + 1) ≤
      Real.log ((n : ℝ) + 2) + Real.log (2 * (s : ℝ) + 1) := by
    have h := Real.log_le_log hbase hmult
    rwa [Real.log_mul (by positivity) (by positivity)] at h
  have h4 : Real.log (4 * (C : ℝ)) ≤ Real.log ((C : ℝ) + 1) + 2 := by
    rw [Real.log_mul (by norm_num) hCR.ne']
    have he : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    rw [he]
    have hh := Real.log_le_log hCR (show (C : ℝ) ≤ (C : ℝ) + 1 by linarith)
    linarith [log_two_le_one]
  have hdiv : (s : ℝ) / (16 * k) = 4 * ((s : ℝ) / (64 * k)) := by
    field_simp
    ring
  have hlogs : Real.log (4 * (C : ℝ)) + 3 * Real.log ((n : ℝ) + 2 * s + 1) ≤
      (s : ℝ) / (16 * k) := by
    rw [hdiv]
    unfold netLog at hquot
    linarith
  have hlogall : Real.log (4 * (C : ℝ) * ((n : ℝ) + 2 * s + 1) ^ 3) ≤
      (s : ℝ) / (16 * k) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    exact hlogs
  have hexp := Real.exp_le_exp.mpr hlogall
  rw [Real.exp_log (by positivity)] at hexp
  have hprod := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-(s : ℝ) / (16 * k))).le
  have he : Real.exp ((s : ℝ) / (16 * k)) * Real.exp (-(s : ℝ) / (16 * k)) = 1 := by
    rw [← Real.exp_add]
    convert Real.exp_zero using 1
    congr 1
    ring
  rw [he] at hprod
  nlinarith

theorem netSize_ghost_large (C n k : ℕ) (hk : 0 < k) :
    4 ≤ (1 / (2 * (k : ℝ))) * netSize C n k := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hs := netSize_lower C n k
  have hl := netLog_lower C n k
  have hm := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 256 * k by positivity)
  have hsmall : 8 * (k : ℝ) ≤ netSize C n k := by nlinarith
  have hdiv : (4 : ℝ) ≤ (netSize C n k : ℝ) / (2 * k) :=
    (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  convert hdiv using 1
  ring

theorem netLog_mono_budget (C n k K : ℕ) (h : k ≤ K) :
    netLog C n k ≤ netLog C n K := by
  have hR : (k : ℝ) ≤ K := by exact_mod_cast h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (show (k : ℝ) + 1 ≤ (K : ℝ) + 1 by linarith)
  unfold netLog
  linarith

theorem netSize_le_linear_log (C n k K : ℕ) (hk : 0 < k) (hK : k ≤ K) :
    (netSize C n k : ℝ) ≤ 257 * (k : ℝ) * netLog C n K := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs := netSize_upper C n k
  have hl := netLog_lower C n k
  have hm := netLog_mono_budget C n k K hK
  have hmul := mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ k by positivity)
  nlinarith

theorem polynomial_budget_log (C n : ℕ) :
    netLog C n ((n + 7) ^ 3) ≤ Real.log ((C : ℝ) + 1) + 4 * Real.log ((n : ℝ) + 2) + 14 := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpoly : (((n + 7) ^ 3 : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 8) ^ 3 := by
    push_cast
    nlinarith [sq_nonneg (n : ℝ)]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (((n + 7) ^ 3 : ℕ) : ℝ) + 1) hpoly
  rw [Real.log_pow] at hlog
  have hscale : (n : ℝ) + 8 ≤ 4 * ((n : ℝ) + 2) := by linarith
  have hs := Real.log_le_log (by positivity : (0 : ℝ) < (n : ℝ) + 8) hscale
  rw [Real.log_mul (by norm_num) (by positivity)] at hs
  have hfour : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_le_one]
  unfold netLog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith

/-- The coarser cubic budget obtained from the proved spatial cell count. -/
theorem scaled_polynomial_budget_log (C n : ℕ) :
    netLog C n (32 * (n + 7) ^ 3) ≤
      Real.log ((C : ℝ) + 1) + 4 * Real.log ((n : ℝ) + 2) + 19 := by
  have hbase : ((32 * (n + 7) ^ 3 : ℕ) : ℝ) + 1 ≤
      32 * ((((n + 7) ^ 3 : ℕ) : ℝ) + 1) := by push_cast; linarith
  have hlog := Real.log_le_log
    (by positivity : (0 : ℝ) < ((32 * (n + 7) ^ 3 : ℕ) : ℝ) + 1) hbase
  rw [Real.log_mul (by norm_num) (by positivity)] at hlog
  have h32 : Real.log (32 : ℝ) ≤ 5 := by
    rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [log_two_le_one]
  have h := polynomial_budget_log C n
  unfold netLog at *
  linarith

end SmallCover
