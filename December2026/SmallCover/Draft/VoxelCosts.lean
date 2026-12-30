import SmallCover.Draft.WindowLabels

/-! Arithmetic and record cost model for the atom and adjacency lists. Four box runs and three final cuts are charged per voxel, including pairs whose second voxel is not needed. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Finset
variable {C : Cutter} {D : Surface} (h : C.ok D)
def cutsFor (a : Coord) (i : Fin 3) := boxCuts a (upper (next a i))
def prepare (C : Cutter) (D : Surface) (a : Coord) :=
  C.time D (boxCuts a (upper a)) +
  (∑ i : Fin 3, (C.time D (cutsFor a i) + (sectionAt C D a i).time)) +
  128*(C.growth*D.n)
def memory (C : Cutter) (D : Surface) (a : Coord) :=
  C.space D (boxCuts a (upper a)) +
  (∑ i : Fin 3, (C.space D (cutsFor a i) + (sectionAt C D a i).space)) +
  128*(C.growth*D.n)
def unitCost (C : Cutter) := 27*C.factor+128*C.growth
def bound (C : Cutter) (D : Surface) := 2^(C.c*7+3)*D.n

theorem linear_bound (C : Cutter) (D : Surface) :
    bound C D = 8*(C.growth*D.n) := by unfold bound Cutter.growth; rw [pow_add]; ring

include h in
theorem local_cost (a : Coord) :
    prepare C D a ≤ unitCost C * sortCost D.n ∧
      memory C D a ≤ 4*D.n+183*(C.growth*D.n) := by
  have t := C.six_cost D h (boxCuts a (upper a)) le_rfl
  have u (i : Fin 3) := C.six_cost D h (cutsFor a i) le_rfl
  have v (i : Fin 3) := C.one_step D (cutsFor a i) h le_rfl (seam a i)
  have w (i : Fin 3) : C.time D (cutsFor a i) + (sectionAt C D a i).time ≤
      7*(C.factor * sortCost D.n) := by
    exact (Nat.add_le_add (u i).1 (v i).2.2.1).trans (by change 6*_+_ ≤ _; omega)
  have z (i : Fin 3) : C.space D (cutsFor a i) + (sectionAt C D a i).space ≤
      D.n+13*(C.growth*D.n) := by
    exact (Nat.add_le_add (u i).2 (v i).2.2.2).trans (by change D.n+6*_+_ ≤ _; omega)
  have r := sum_le_sum (s:=univ) (fun i _ => w i)
  have q := sum_le_sum (s:=univ) (fun i _ => z i)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at r q
  constructor
  · have f : C.growth*D.n ≤ C.growth*sortCost D.n :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    apply (Nat.add_le_add (Nat.add_le_add t.1 r) (Nat.mul_le_mul_left 128 f)).trans
    change 6*_+_+_ ≤ _
    unfold unitCost; exact le_of_eq (by ring)
  apply (Nat.add_le_add (Nat.add_le_add t.2 q) (le_refl (128*(C.growth*D.n)))).trans
  change D.n + 6*_+_+_ ≤ _
  omega

def records (C : Cutter) (D : Surface) (L : Finset Coord) (b : ℕ) :=
  (copies b id L).card + 2*(raw C D L b).card + (arcs C D L b).card

include h in
theorem records_bound (n : 0 < D.n) (L : Finset Coord) {b : ℕ} (p : 0 < b) :
    records C D L b ≤ 32*b^3*bound C D*L.card := by
  have u : (sites C D L).card ≤ L.card*bound C D :=
    (sites_size h L).trans (Nat.mul_le_mul_left _ (by rw [linear_bound]; omega))
  have e : (edges C D L).card ≤ L.card*bound C D :=
    (edges_size h L).trans (Nat.mul_le_mul_left _ (by rw [linear_bound]; omega))
  have g : 1 ≤ bound C D := by change 0 < _; unfold bound; positivity
  exact graph_records _ _ _ Prod.fst _ g p u e

end SmallCover.Draft.Clip
