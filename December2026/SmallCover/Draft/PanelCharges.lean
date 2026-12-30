import SmallCover.Draft.PanelBatch

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 280000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

open Finset Clip
attribute [local irreducible] Grid.zone
namespace View
/-! Charge a fixed polynomial in the mesh size per local arrangement,
component table, row test or mesh traversal. The argument tracks the
dependence on b, on the list of sites and on the output length. -/

def words (n : ℕ) := 4096*(n+20)^2*(cap (n+12)+1)^8
def arrays (V : View J) (L : Finset Coord) (b : ℕ) :=
  10 + L.card + (groups L b).card + L.card*(b+1)^3 + V.tests L b
def units (n : ℕ) := 10 + 19^3*8*(3+cap n^2)
def visitCost (n b : ℕ) := words n * sortCost (units n * b^6)
def releaseCost (n b : ℕ) := 29*visitCost n b
def total (n b sites jobs : ℕ) := (sites+1)*visitCost n b + jobs*words n

variable (V : View J)

theorem arrays_bound (L : Finset Coord) (b : ℕ) :
    V.arrays L b ≤ 10 + L.card*(b+1)^3*(3+cap (Fintype.card J)^2) := by
  have h := card_le_card (complete_sub L b)
  have e : L.card ≤ L.card*(b+1)^3 := Nat.le_mul_of_pos_right _ (by positivity)
  unfold arrays
  apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left e 10) (h.trans e)) le_rfl) (V.tests_bound L b)).trans_eq
  ring

theorem neighborhood_work (p : 0 < b) (u : Block) :
    words (Fintype.card J)*sortCost (V.arrays (neighborhood b u) b) ≤ visitCost (Fintype.card J) b := by
  apply Nat.mul_le_mul_left
  apply sort_mono
  apply (V.arrays_bound _ _).trans
  have h : (neighborhood b u).card * (b+1)^3 ≤ 19^3*8*b^6 :=
    (Nat.mul_le_mul (neighborhood_size u p) (Nat.pow_le_pow_left (show b+1 ≤ 2*b by omega) 3)).trans_eq
      (by ring)
  unfold units
  rw [add_mul 10]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
    ((Nat.mul_le_mul_right _ h).trans_eq (by ring))

theorem visit_shape (n b : ℕ) :
    visitCost n b ≤ words n * units n * (units n + 6 + 1) * b^6 * lg b := by
  have r := lg_power (b:=b) (by decide : 1 ≤ 6)
    (Nat.mul_le_mul_right (b^6) (Nat.lt_two_pow_self (n:=units n)).le)
  unfold visitCost sortCost
  exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ r)).trans_eq (by ring)

theorem release_shape (n b : ℕ) :
    releaseCost n b ≤ (29 * (words n * units n * (units n + 6 + 1))) * b^6 * lg b :=
  (Nat.mul_le_mul_left _ (visit_shape n b)).trans_eq (by ring)

theorem mesh_charge (v : V.Job b) : (V.render b v).length ≤ words (Fintype.card J) := by
  apply (V.mesh_size v).trans
  have a : cap (Fintype.card J) ≤ cap (Fintype.card J+12)+1 :=
    le_trans (show cap (Fintype.card J) ≤ cap (Fintype.card J+12) from by unfold cap; gcongr; omega)
      (Nat.le_succ _)
  apply (Nat.pow_le_pow_left a 3).trans
  exact (Nat.pow_le_pow_right (Nat.succ_pos _) (by decide : 3 ≤ 8)).trans
    (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4096*(Fintype.card J+20)^2))

theorem reserve (n : ℕ) (p : 0 < b) : (b+1)^3*words n ≤ visitCost n b := by
  have w : 8 ≤ units n := by unfold units; omega
  have h : (b+1)^3 ≤ units n*b^6 := calc
    _ ≤ (2*b)^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*b^3 := by ring
    _ ≤ _ := Nat.mul_le_mul w (Nat.pow_le_pow_right p (by decide))
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ (h.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem tick (n : ℕ) (p : 0 < b) : words n ≤ visitCost n b :=
  (Nat.le_mul_of_pos_left _ (by positivity : 0 < (b+1)^3)).trans (reserve n p)

theorem overall {s k m : ℕ} (n : ℕ) (p : 0 < b) (g : 0 < k) (h : s ≤ 8*k) (u : m ≤ (b+1)^3*k) :
    total n b s m ≤ k*releaseCost n b := by
  have e : m*words n ≤ k*visitCost n b := by
    refine (Nat.mul_le_mul_right _ u).trans ?_
    rw [mul_comm _ k,mul_assoc]
    exact Nat.mul_le_mul_left _ (reserve n p)
  apply (Nat.add_le_add (Nat.mul_le_mul_right (visitCost n b) (show s+1 ≤ 9*k by omega)) e).trans
  rw [← add_mul,releaseCost,← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem per_release (n : ℕ) (p : 0 < b) (s i : ℕ) :
    (deadline s (i+1)+1-deadline s i) * visitCost n b + words n ≤ releaseCost n b := by
  have t := (spacing s i).2.2
  refine (Nat.add_le_add (Nat.mul_le_mul_right _
    (show deadline s (i+1)+1-deadline s i ≤ 28 by omega)) (tick n p)).trans_eq ?_
  rw [releaseCost,show 29 = 28+1 by rfl,add_mul,one_mul]

end View
end SmallCover.Draft.Panels
