import SmallCover.Draft.ChannelCorrect
import SmallCover.Draft.SimpleSize

/-! Composition of the paper's two geometric constructions. For this
route the original graph drawing is accompanied by its boundary cycles
and marked top edges. The alternative bar-tree reduction does not need
this additional input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

open Gadgets
variable {m n k : ℕ} {a b : Fin n → ℤ}

theorem marked_reduction (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    (M : Marked (reduceGraph input k).faces a b) :
    let q := openHoles (reduceGraph input k) a b
    0 < q.denominator ∧ 0 < q.budget ∧ q.budget ≤ (120*k+41)^2 ∧
    q.faces.length ≤ (2*n+1)*emittedBound (max m 4) k+2*n ∧ simple q.region ∧
    ((∃ L ≤ q.budget, discoCover 1 q.region L) ↔ finiteClique input.toFinset k) ∧
    ((∃ L ≤ q.budget, discoPartition 1 q.region L) ↔ finiteClique input.toFinset k) ∧
    ((∃ L ≤ q.budget, HasBoxes 1 q.region L) ↔ finiteClique input.toFinset k) := by
  obtain ⟨pos,kb,poly,_,eq⟩ := executable_reduction input hk
  obtain ⟨_,_,w,size,s,_,_,_,_,all⟩ := open_correct M pos
  have p : 0 < (reduceGraph input k).budget := by
    rw [reduceGraph,compiler_budget]
    exact budget_pos (by omega)
  have g := disco_equivalence zero_lt_one poly.parts
  refine ⟨w,p,kb,size.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (emitted_size input)) _),
    s,?_,?_,?_⟩
  · exact (exists_congr fun L => and_congr_right fun _ =>
      (all L).2.1.trans (g L).2).trans eq
  · exact (exists_congr fun L => and_congr_right fun _ =>
      (all L).2.2.trans (g L).1).trans eq
  exact (exists_congr fun L => and_congr_right fun _ => (all L).1).trans eq

end SmallCover.Draft.Mesh.Surgery
