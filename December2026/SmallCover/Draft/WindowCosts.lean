import SmallCover.Draft.VoxelCosts

/-! The algorithm prices complete record arrays, including rejected edges and empty voxels. Comparison sorting and graph component traversal are charged on these arrays. Constants in this model are independent of the window side. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Finset
variable {C : Cutter} {D : Surface} (h : C.ok D) (L : Finset Coord) {b : ℕ}
def capacity (C : Cutter) (D : Surface) (s b : ℕ) := 32*b^3*bound C D*s
def batchCost (C : Cutter) (D : Surface) (L : Finset Coord) (b : ℕ) :=
  let r := capacity C D L.card b
  (∑ a ∈ L, prepare C D a) + 256*(sortCost r + r)
def overhead (C : Cutter) := unitCost C + 256
def inflate (C : Cutter) := 2^(C.c*7+3)*(C.c*7+3+2)
def glueFactor (C : Cutter) := overhead C * 321 * inflate C
def haloFactor (C : Cutter) := overhead C * 40000000 * inflate C

theorem sort_mono {n m} (g : n ≤ m) : sortCost n ≤ sortCost m :=
  Nat.mul_le_mul g (lg_mono g)
theorem scaled_log (C : Cutter) (D : Surface) (x y : ℕ) :
    lg (x*bound C D*y) ≤ (C.c*7+3+2)*lg (x*D.n*y) := by
  apply lg_power (by decide : 1 ≤ 1)
  unfold bound
  rw [pow_one]
  exact le_of_eq (by ring)

include h in
theorem batch_bound (b : ℕ) :
    batchCost C D L b ≤ overhead C * glueCost (bound C D) L.card (capacity C D L.card b) := by
  have r : D.n ≤ bound C D := Nat.le_mul_of_pos_left _ (by positivity)
  have g := sum_le_sum (s:=L) (fun a _ => (local_cost h a).1.trans
    (Nat.mul_le_mul_left (unitCost C) (sort_mono r)))
  rw [sum_const,smul_eq_mul,mul_left_comm] at g
  unfold batchCost
  apply (Nat.add_le_add g (le_refl _)).trans
  rw [glueCost,add_assoc (L.card*_ ),mul_add (overhead C),overhead]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

include h in
theorem assemble_windows (hn : 0 < D.n) (hb : 0 < b) :
    records C D L b ≤ capacity C D L.card b ∧
    batchCost C D L b ≤ glueFactor C*b^3*D.n*L.card*lg (b*D.n*L.card) := by
  refine ⟨records_bound h hn L hb,(batch_bound h L b).trans ?_⟩
  apply (Nat.mul_le_mul_left (overhead C)
    (glue_work (n:=bound C D) (s:=L.card) hb le_rfl)).trans
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (scaled_log C D b L.card))).trans
  unfold bound glueFactor inflate
  exact le_of_eq (by ring)

include h in
theorem assemble_halo (hb : 0 < b) (hl : L.card ≤ 19^3*b^3) :
    batchCost C D L b ≤ haloFactor C*b^6*D.n*lg (b*D.n) := by
  apply (batch_bound h L b).trans
  apply (Nat.mul_le_mul_left (overhead C) (halo_work (n:=bound C D) hb hl le_rfl)).trans
  have g := scaled_log C D b 1
  simp only [mul_one] at g
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ g)).trans
  unfold bound haloFactor inflate
  exact le_of_eq (by ring)

end SmallCover.Draft.Clip
