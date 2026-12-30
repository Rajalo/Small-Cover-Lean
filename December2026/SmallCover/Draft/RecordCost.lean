import SmallCover.Draft.WindowWork
import SmallCover.Draft.BlockSolution
import Mathlib.Data.Nat.Log

/-! Explicit composition of the operation bounds for clipping, comparison sorting and linear graph traversal. The primitive work charges are stated separately from the structural record counts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

def lg (n : ℕ) := Nat.log 2 (n+2)+1
def sortCost (n : ℕ) := n * lg n
theorem lg_mono {a b} (h : a ≤ b) : lg a ≤ lg b :=
  Nat.succ_le_succ (Nat.log_mono_right (Nat.add_le_add_right h 2))

theorem lg_power {a b c p : ℕ} (hp : 1 ≤ p) (h : a ≤ 2^c*b^p) :
    lg a ≤ (c+p+1)*lg b := by
  have hb : b^p+2 ≤ (b+2)^p := by
    cases p with
    | zero => omega
    | succ p =>
      have e := Nat.pow_le_pow_left (show b ≤ b+2 by omega) p
      have z : 1 ≤ (b+2)^p := Nat.one_le_pow _ _ (by omega)
      rw [pow_succ,pow_succ]
      nlinarith
  have e : a+2 ≤ 2^c*(b+2)^p := by
    have h1 : 1 ≤ (2:ℕ)^c := Nat.one_le_pow _ _ (by decide)
    nlinarith [Nat.mul_le_mul_left (2^c) hb]
  have f := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (b+2)
  have bound : a+2 ≤ 2^(c+lg b*p) := by
    rw [pow_add,pow_mul]
    exact e.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left f.le _))
  have g := Nat.log_mono_right (b:=2) bound
  rw [Nat.log_pow (by decide)] at g
  have bg : 1 ≤ lg b := Nat.succ_pos _
  change Nat.log 2 (a+2)+1 ≤ _
  nlinarith

/-- One unit charge for comparison sort and one for a linear graph pass.
If both cost at most a fixed multiple of these charges, the same multiplier
applies to the conclusion. -/
def glueCost (n s r : ℕ) := s * sortCost n + sortCost r + r

theorem glue_work {b n s r : ℕ} (hb : 1 ≤ b) (hr : r ≤ 32*b^3*n*s) :
    glueCost n s r ≤ 321*b^3*n*s*lg (b*n*s) := by
  by_cases hs : s = 0
  · subst s
    simp at hr
    simp [glueCost,sortCost,hr]
  have sp : 1 ≤ s := by omega
  have e : r ≤ 2^5*(b*n*s)^3 := by
    rw [mul_pow,mul_pow]
    exact hr.trans (by
      have h := Nat.le_self_pow (by decide : 3 ≠ 0) n
      have h' := Nat.le_self_pow (by decide : 3 ≠ 0) s
      calc
        _ ≤ 32*b^3*n^3*s^3 := by gcongr
        _ = _ := by ring)
  have l := lg_power (by decide : 1 ≤ 3) e
  have nle : n ≤ b*n*s := (Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_right _ sp)
  have l₁ := lg_mono nle
  have a : s*sortCost n ≤ b^3*n*s*lg (b*n*s) := by
    unfold sortCost
    rw [← mul_assoc,mul_comm s n]
    exact Nat.mul_le_mul (by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)) l₁
  have m := Nat.mul_le_mul hr l
  have p : 1 ≤ lg (b*n*s) := Nat.succ_pos _
  unfold glueCost sortCost at *
  nlinarith only [a,m,hr.trans (Nat.le_mul_of_pos_right _ p)]

theorem halo_work {b n s r : ℕ} (hb : 1 ≤ b) (hs : s ≤ 19^3*b^3)
    (hr : r ≤ 32*b^3*n*s) :
    glueCost n s r ≤ 40000000*b^6*n*lg (b*n) := by
  have h : b*n*s ≤ 2^13*(b*n)^4 := by
    calc
      _ ≤ b*n*(8192*b^3) := by
        apply Nat.mul_le_mul_left
        exact hs.trans (Nat.mul_le_mul_right _ (by decide))
      _ = 2^13*b^4*n := by ring
      _ ≤ 2^13*b^4*n^4 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) n)
      _ = _ := by rw [mul_pow,mul_assoc]
  have l := lg_power (by decide : 1 ≤ 4) h
  have t := Nat.mul_le_mul (Nat.mul_le_mul_left (321*b^3*n) hs) l
  exact (glue_work hb hr).trans (t.trans (by
    have z := Nat.zero_le (b^6*n*lg (b*n))
    nlinarith only [z]))

end SmallCover.Draft.Grid
