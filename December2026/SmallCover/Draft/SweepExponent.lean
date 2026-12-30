import SmallCover.Draft.SweepResult

/-! A single uniform majorant in the input length and Mq². The exponent of the input length is independent of both parameters. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Ray
def baseSize (n B M q : ℕ) := 2^(M*q^2)*(n+B+1)
theorem powers_small {u : ℕ} (h : 1 ≤ u) :
    u ≤ u^2 ∧ u ≤ u^3 ∧ u ≤ u^4 ∧ u ≤ u^25 ∧ u^3 ≤ u^25 ∧ u^12 ≤ u^25 := by
  refine ⟨Nat.le_self_pow (by decide) _, Nat.le_self_pow (by decide) _, Nat.le_self_pow (by decide) _,
    Nat.le_self_pow (by decide) _, Nat.pow_le_pow_right h (by decide),Nat.pow_le_pow_right h (by decide)⟩

theorem base_size (n B : ℕ) {M q : ℕ} (m : 1 ≤ M) (p : 1 ≤ q) :
    let u := baseSize n B M q
    1 ≤ u ∧ n ≤ u ∧ B ≤ u ∧ q ≤ u ∧ M*q ≤ u ∧ sizeBound (M*q) q ≤ u^4 := by
  intro u
  have a : 2^(M*q^2) ≤ u := Nat.le_mul_of_pos_right _ (by omega)
  have b : n+B+1 ≤ u := Nat.le_mul_of_pos_left _ (by positivity)
  have w : q ≤ M*q := Nat.le_mul_of_pos_left _ m
  have y : M*q ≤ M*q^2 := Nat.mul_le_mul_left M (Nat.le_self_pow (by decide) _)
  have k := y.trans ((Nat.lt_two_pow_self (n:=M*q^2)).le.trans a)
  refine ⟨by omega,by omega,by omega,by omega,k,?_⟩
  apply le_trans _ (Nat.pow_le_pow_left a 4)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by nlinarith only [scaled_width q M m p])

theorem width_estimate {n B N q u : ℕ} (v : 1 ≤ u) (a : n ≤ u) (b : B ≤ u)
    (c : q ≤ u) (d : N ≤ u) : sweepWidth n B N q + 1 ≤ 30000*u^2 := by
  have w : (N+q+1)^2 ≤ (3*u)^2 := Nat.pow_le_pow_left (by omega) _
  rw [mul_pow] at w
  have e := (powers_small v).1
  unfold sweepWidth digits testWidth pointWidth localBits
  omega

theorem mark_estimate {n B N q u : ℕ} (v : 1 ≤ u) (a : n ≤ u) (b : B ≤ u)
    (c : q ≤ u) (d : N ≤ u) : initialCost n (localBits B q) N ≤ 540000*u^3 := by
  have w : markBudget n+64 ≤ 531000*u := by unfold markBudget; omega
  have g : N*(N*(markBudget n+64)) ≤ 531000*u^3 := by
    exact (Nat.mul_le_mul d (Nat.mul_le_mul d w)).trans (by ring_nf; exact le_rfl)
  have e := (powers_small v).2.1
  unfold initialCost localBits
  omega

theorem sweep_estimate {N q u : ℕ} (v : 1 ≤ u) (c : q ≤ u) (d : N ≤ u)
    (z : sizeBound N q ≤ u^4) : sweepBudget N q ≤ 40000000*u^25 := by
  have g : blockCost N q ≤ 3359232*u^8 := by
    have h : N+q+1 ≤ 3*u := by omega
    exact (Nat.mul_le_mul_left 512 (Nat.pow_le_pow_left h 8)).trans (by ring_nf; exact le_rfl)
  have w : N*rowBudget N q ≤ 23514624*u^25 :=
    (Nat.mul_le_mul d (Nat.mul_le_mul (Nat.mul_le_mul_left 7 (Nat.pow_le_pow_left z 4)) g)).trans
      (by ring_nf; exact le_rfl)
  obtain ⟨_,_,f,b,_,e⟩ := powers_small v
  have t : sizeBound N q+1 ≤ 2*u^4 := by omega
  have l : (sizeBound N q+1)*blockCost N q ≤ 6718464*u^12 :=
    (Nat.mul_le_mul t g).trans (by ring_nf; exact le_rfl)
  unfold sweepBudget
  omega

def uniformTime (n B M q : ℕ) :=
  (41000000 * 30000^3) * 2^(31*M*q^2) * (n+B+1)^31

theorem tile_exponent (n B : ℕ) {M q : ℕ} (m : 1 ≤ M) (p : 1 ≤ q) :
    tileTime n B (M*q) q ≤ uniformTime n B M q := by
  let u := baseSize n B M q
  obtain ⟨v,a,b,c,d,z⟩ := base_size n B m p
  have x := mark_estimate v a b c d
  have y := sweep_estimate v c d z
  have e := (powers_small v).2.2.2.2.1
  have work : initialCost n (localBits B q) (M*q)+sweepBudget (M*q) q ≤ 41000000*u^25 :=
    by unfold u; omega
  have form : uniformTime n B M q = 41000000*u^25 * (30000*u^2)^3 := by
    have mul (r s : ℕ) : (41000000*30000^3)*r^31*s^31 =
        41000000*(r*s)^25 * (30000*(r*s)^2)^3 := by ring
    unfold uniformTime
    rw [show 31*M*q^2=M*q^2*31 by ring, pow_mul 2 (M*q^2) 31]
    exact mul _ _
  rw [form]
  exact Nat.mul_le_mul work (Nat.pow_le_pow_left (width_estimate v a b c d) 3)

end SmallCover.Draft.Planar
