import SmallCover.Draft.MatchingCaps

/-! Conversion from a single split on oriented meshes to the ordinary cap interface. The extra sorting step preserves linear space and the comparison-time bound. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
structure Splitter where
  c : ℕ
  run : ∀ D p, PairOutput D p
  cost : ∀ D p, canSlice D p → let r := run D p
    (∀ u, (r.get u).n ≤ 2^c * D.n) ∧
      r.time ≤ 2^c * sortCost D.n ∧ r.space ≤ 2^c * D.n

namespace Splitter
variable (F : Splitter) {D : Surface} {p : Blade}
def factor (c : ℕ) := 2^c + 128*(2^(c+4)*(c+4+2))

theorem tag_count (h : canSlice D p) : (F.run D p).amount ≤ 2^(F.c+4)*D.n := by
  let R := F.run D p
  have z (u : Bool) : (faceList (R.get u)).length ≤ 5*(2^F.c*D.n) :=
    (R.result h u).size.trans (Nat.mul_le_mul_left 5 ((F.cost D p h).1 u))
  apply (Nat.add_le_add (z false) (z true)).trans
  rw [pow_add]
  linarith only [Nat.zero_le (2^F.c*D.n)]

theorem tag_sort (h : canSlice D p) :
    sortCost (F.run D p).amount ≤ 2^(F.c+4)*(F.c+4+2)*sortCost D.n := by
  have m := F.tag_count h
  have a := lg_power (p:=1) le_rfl (c:=F.c+4) (b:=D.n) (by simpa using m)
  exact (Nat.mul_le_mul m a).trans (le_of_eq (by unfold sortCost; ring))

theorem price (h : canSlice D p) :
    let r := (F.run D p).marked
    let d := 2^(factor F.c)
    r.n ≤ d * D.n ∧ (∀ u, (r.get u).n ≤ d * D.n) ∧
      r.time ≤ d * sortCost D.n ∧ r.space ≤ d * D.n := by
  intro r d
  let R := F.run D p
  let a := 2^(F.c+4)*(F.c+4+2)
  have f : 2^F.c + 128*a ≤ d := (Nat.lt_two_pow_self (n:=factor F.c)).le
  have g : 2^F.c ≤ d := (Nat.le_add_right _ _).trans f
  have v : R.amount ≤ a*D.n := (F.tag_count h).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have u : a ≤ d := (Nat.le_mul_of_pos_left a (by decide : 0 < 128)).trans ((Nat.le_add_left _ _).trans f)
  obtain ⟨s,t,w⟩ := F.cost D p h
  refine ⟨?_,fun i => (s i).trans (Nat.mul_le_mul_right D.n g),?_,?_⟩
  · have l : R.common.length ≤ (faceList (R.get false)).length := List.length_filter_le _ _
    exact l.trans ((Nat.le_add_right _ _).trans (v.trans (Nat.mul_le_mul_right D.n u)))
  · apply (Nat.add_le_add t (Nat.mul_le_mul_left 128 (F.tag_sort h))).trans
    rw [← mul_assoc 128,← add_mul]
    exact Nat.mul_le_mul_right _ f
  apply (Nat.add_le_add w (Nat.mul_le_mul_left 128 v)).trans
  rw [← mul_assoc 128,← add_mul]
  exact Nat.mul_le_mul_right _ f

def capper : Capper where
  c := factor F.c
  run D p := (F.run D p).marked
  cost _ _ := F.price
end Splitter

end SmallCover.Draft.Clip.Position
