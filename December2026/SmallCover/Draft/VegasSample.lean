import SmallCover.Draft.TrialCertificate
import SmallCover.Draft.MeshCover

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 8192

/-! Use only integer arithmetic to set the sample size. A guess
index i stands for i+1, up through the universal local budget. -/
abbrev Guess (n : ℕ) := Fin (localBudget n)
def number {n : ℕ} (i : Guess n) := i.val + 1
def rate (n : ℕ) := 256*(32 + 4*Nat.clog 2 (n+2))
def amount {n : ℕ} (i : Guess n) := rate n * number i

variable {n : ℕ}

theorem pos (i : Guess n) : 0 < number i := Nat.succ_pos _
theorem cap (i : Guess n) : number i ≤ localBudget n := i.isLt

theorem log_bound (n : ℕ) :
    Real.log ((n:ℝ)+2) ≤ Nat.clog 2 (n+2) ∧
    (Nat.clog 2 (n+2):ℝ) ≤ 2*Real.log ((n:ℝ)+2)+1 := by
  have h : (n:ℝ)+2 ≤ (2:ℝ)^Nat.clog 2 (n+2) := by
    exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) (n+2))
  have w := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at w
  have q : (2:ℝ)^(Nat.clog 2 (n+2)-1) < (n:ℝ)+2 := by
    exact_mod_cast (Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < n+2))
  have a := Real.log_le_log (by positivity) q.le
  rw [Real.log_pow] at a
  have m : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have k := mul_le_mul_of_nonneg_left m (Nat.cast_nonneg (α:=ℝ) (Nat.clog 2 (n+2)-1))
  have t : 1 ≤ Nat.clog 2 (n+2) := Nat.clog_pos (by decide) (by omega)
  rw [Nat.cast_sub t,Nat.cast_one] at a k
  exact ⟨w.trans (mul_le_of_le_one_right (by positivity) log_two_le_one),by linarith⟩

theorem large (i : Guess n) : 256 * (number i:ℝ) * netLog 6912 n (number i) ≤ amount i := by
  have r := (netLog_mono_budget 6912 n _ _ (cap i)).trans (scaled_polynomial_budget_log 6912 n)
  have z := Real.log_le_log (by norm_num : 0 < ((6912:ℕ):ℝ)+1)
    (by norm_num : ((6912:ℕ):ℝ)+1 ≤ (2:ℝ)^13)
  rw [Real.log_pow] at z
  norm_num at z
  have v : netLog 6912 n (number i) ≤ 32+4*(Nat.clog 2 (n+2):ℝ) := by
    norm_num at r
    linarith [(log_bound n).1,log_two_le_one]
  unfold amount rate
  push_cast
  exact (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 256*(number i:ℝ))).trans_eq (by ring)

theorem factor (n : ℕ) : (8:ℝ)*rate n ≤ 2048*(36+8*Real.log ((n:ℝ)+2)) := by
  unfold rate
  push_cast
  linarith [(log_bound n).2]

theorem rate_bound (n : ℕ) : rate n ≤ 256*(32+4*(n+2)) := by
  have h : Nat.clog 2 (n+2) ≤ n+2 :=
    (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (Nat.lt_two_pow_self (n:=n+2)).le
  unfold rate
  omega

variable {X C : Type} [Fintype C] (hit : C → X → Prop) (D : Set X)

theorem failure (i : Guess n) (p : Distribution C) (trace : CubicTraceBound hit D 6912 n) :
    prob (iid p (Fin (amount i))) (BadSample p hit D (1/(2*(number i:ℝ)))) ≤ 1/2 := by
  let k := number i
  have hk := pos i
  have ghost : 4 ≤ (1/(2*(k:ℝ))) * Fintype.card (Fin (amount i)) := by
    rw [Fintype.card_fin]
    exact (netSize_ghost_large 6912 n k hk).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.ceil_le.mpr (large i))) (by positivity))
  have hp := epsilon_net_failure_bound (I:=Fin (amount i)) p hit D (1/(2*(k:ℝ)))
    (6912*(n+2*amount i+1)^3) ghost (trace (amount i))
  have eq : -(1/(2*(k:ℝ))) * amount i / 8 = -(amount i:ℝ)/(16*k) := by
    have z : (0:ℝ) < k := by exact_mod_cast hk
    field_simp [z.ne']
    ring_nf
    simp
  norm_num only [Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,
    Nat.cast_one,Nat.cast_ofNat] at hp
  rw [eq] at hp
  have t := cubic_tail_le_half 6912 n k (amount i) (by decide) hk (large i)
  exact hp.trans (by simpa only [mul_assoc,Nat.cast_ofNat] using t)

end SmallCover.Draft.Vegas

