import SmallCover.Draft.DelayCharge
import SmallCover.Draft.BlockBudget

/-! The same finite set of jobs is recovered locally and streamed without repetition. Instantiate the argument on the vertex identifiers returned by the cutter. No global atom table is required as an input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
open Grid Stars Finset
attribute [local irreducible] Grid.zone
variable {C : Cutter} {D : Surface} {P : Set Space} {O : Finset (Set Space)} {b : ℕ}
  (h : C.ok D) (hd : D.material = interior P) (n : 0 < D.n)
  (p : 0 < b) (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O)

def before (s : Finset Triple) (m : ℕ) :=
  if l : m ≤ s.card then prior s m l else none
def bill (C : Cutter) (D : Surface) (b : ℕ) (s : Finset Triple) :=
  (∑ i ∈ range (s.card+1), tick C D b (before s i))

include h hd n old cov in
theorem mesh_listing (reg : closure (interior P) = P) :
    ∃ (_inst : Fintype (Vertex C D)) (G : Atoms (interior P) (address C D) (interpret h)),
    let B := activeBlocks b (address C D)
    let s := sortedBlocks B
    let F := (G.layout p).policy
    let L := arrivals G p s.card
    let T := delay C D.n b
    (∀ u, G.solution p ∩ F.incident u = F.run (B ∩ zone u 8) 8 ∩ F.incident u ∧
      batchCost C D (neighborhood b u) b ≤ haloFactor C*b^6*D.n*lg (b*D.n)) ∧
    (∀ i ≤ s.card, three C D b (before s i) = atRank s i) ∧
    L.Nodup ∧ L.toFinset = G.solution p ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let m := deadline s.card (i.val+1)
      (∃ h' : i.val < (arrivals G p m).length, (arrivals G p m)[i.val] = L[i.val]) ∧
      (∑ j ∈ Ico (deadline s.card i.val) (m+1), tick C D b (before s j))+1 ≤ T) ∧
    tick C D b (before s s.card)+1 ≤ T ∧ s.card ≤ 8*O.card ∧
    bill C D b s + L.length ≤ (8*O.card+1)*(factor C * baseTime D.n b) + (b+1)^3*O.card ∧
    L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P ((b:ℝ)+1) j.2) ∧
    P ⊆ ⋃ j ∈ L.toFinset, j.2 := by
  obtain ⟨f,G⟩ := actual_atoms old cov h hd
  letI : Fintype (Vertex C D) := Fintype.ofFinite _
  refine ⟨inferInstance,G,?_⟩
  intro B s F L T
  obtain ⟨d,e,l,m⟩ := fifo G p old cov
  have count : s.card ≤ 8*O.card := batch_number old cov G p
  have z := G.selected_cover reg p old cov
  have v : L.toFinset = G.solution p := e
  have sz : L.length ≤ (b+1)^3*O.card := by
    rw [← List.toFinset_card_of_nodup d,v]
    exact z.1
  refine ⟨fun u => ⟨G.query_solution p u,neighborhood_cost h u p⟩,?_,d,e,l,?_,?_,count,
    Nat.add_le_add ?_ sz,sz,?_,?_⟩
  · intro i a
    rw [before,dif_pos a]
    exact ranked _ (block_next G h hd p) i a
  · intro i m'
    exact ⟨(m i).2,delay_time h n p _ _ _⟩
  · have w := interval_time h n p (before s) s.card s.card (by omega)
    simpa [Nat.Ico_succ_singleton] using w
  · unfold bill
    apply (sum_le_sum (s:=range (s.card+1)) (fun i _ => tick_time h n p (before s i))).trans
    rw [sum_const,smul_eq_mul,card_range]
    exact Nat.mul_le_mul_right _ (by omega)
  · intro j hj
    exact z.2.1 j (by rw [← v]; exact List.mem_toFinset.mpr hj)
  rw [v]; exact z.2.2
end Cursor

end SmallCover.Draft.Clip
