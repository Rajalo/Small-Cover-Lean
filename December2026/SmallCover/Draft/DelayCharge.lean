import SmallCover.Draft.CursorCharge

/-! Bound a local query and a whole release interval, allowing a failed final successor query. A scan is charged to the complete copied arrays, including inverse incidence lists. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
open Grid Stars Finset
variable {C : Cutter} {D : Surface} {b : ℕ}
attribute [local irreducible] Grid.zone

def baseTime (n b : ℕ) := b^6*n*lg (b*n)
def factor (C : Cutter) := 7*rate C+haloFactor C+1
def tick (C : Cutter) (D : Surface) (b : ℕ) (q : Option Triple) :=
  work C D b q + (match three C D b q with
    | none => 0
    | some w => batchCost C D (neighborhood b (unpack w)) b) + 1

theorem base_dom (p : 0 < b) (n : ℕ) : sortCost n ≤ baseTime n b :=
  Nat.mul_le_mul (Nat.le_mul_of_pos_left n (by positivity))
    (lg_mono (Nat.le_mul_of_pos_left _ p))

theorem tick_time (h : C.ok D) (n : 0 < D.n) (p : 0 < b) (q) :
    tick C D b q ≤ factor C * baseTime D.n b := by
  have z : 1 ≤ baseTime D.n b := (show 0 < sortCost D.n from
    Nat.mul_pos n (Nat.succ_pos _)).trans_le (base_dom p _)
  rw [tick,factor,add_mul,one_mul,add_mul,mul_assoc 7]
  apply Nat.add_le_add _ z
  apply Nat.add_le_add ((work_bound C D b h _).trans
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (base_dom p _))))
  split
  · exact Nat.zero_le _
  rename_i w _
  simpa only [baseTime,mul_assoc] using neighborhood_cost h (unpack w) p

def delay (C : Cutter) (n b : ℕ) := (28*factor C+1)*baseTime n b
theorem interval_time (h : C.ok D) (n : 0 < D.n) (p : 0 < b) (q : ℕ → Option Triple)
    (r l : ℕ) (m : l ≤ r+27) :
    (∑ i ∈ Ico r (l+1), tick C D b (q i)) + 1 ≤ delay C D.n b := by
  rw [delay,add_mul,one_mul,mul_assoc 28]
  apply Nat.add_le_add _ ((show 0 < sortCost D.n from
    Nat.mul_pos n (Nat.succ_pos _)).trans_le (base_dom p _))
  apply (sum_le_sum (s:=Ico r (l+1)) fun i _ => tick_time h n p (q i)).trans
  rw [sum_const,smul_eq_mul,Nat.card_Ico]
  exact Nat.mul_le_mul_right _ (by omega)

theorem delay_time (h : C.ok D) (n : 0 < D.n) (p : 0 < b)
    (q : ℕ → Option Triple) (N k : ℕ) :
    (∑ i ∈ Ico (deadline N k) (deadline N (k+1)+1), tick C D b (q i)) + 1 ≤
      delay C D.n b :=
  interval_time h n p q _ _ (spacing N k).2.2
end Cursor

end SmallCover.Draft.Clip
