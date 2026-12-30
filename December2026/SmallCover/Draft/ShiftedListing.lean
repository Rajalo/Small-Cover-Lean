import SmallCover.Draft.MeshListing
import SmallCover.Draft.CapFromMesh

/-! Lemmas 17–19 on a shifted simplicial boundary. Only one ordinary
plane-clipping operation with tagged cap triangles is an algorithmic input.
In particular there is no assumption about subsequent cuts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000
open Grid Stars Finset Cursor
attribute [local irreducible] Grid.zone
variable {D : Surface} {P : Set Space} {U : Set Space} {O : Finset (Set Space)}
  {b m : ℕ} {M : Fin m → Grid.Triple}
  (F : Capper) (S : Simplicial M U) (e : Embedded D) (d : D.material = move M U)
  (n : 0 < D.n) (p : 0 < b)
include F S e d in
theorem clip_and_copy (a : Coord) (L : Finset Coord) (hn : 0 < D.n) (hb : 0 < b) :
    let C := F.single.cutter
    let h := ready F.single S e d
    Atoms D.material (address C D) (interpret h) ∧
    (∀ x y : Vertex C D, (x.val,y.val) ∈ edges C D L ↔ x.val.1 ∈ L ∧ y.val.1 ∈ L ∧
      faceEdge D.material (address C D) (interpret h) x y) ∧
    (prepare C D a ≤ unitCost C * sortCost D.n ∧ memory C D a ≤ 4*D.n+183*(C.growth*D.n)) ∧
    records C D L b ≤ capacity C D L.card b ∧
    batchCost C D L b ≤ glueFactor C*b^3*D.n*L.card*lg (b*D.n*L.card) := by
  intro C h
  exact ⟨reconstructed h,edges_iff h L,local_cost h a,assemble_windows h L hn hb⟩

include F S e d n p in
theorem shifted_listing (hd : D.material = interior P) (reg : closure (interior P) = P)
    (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O) :
    let C := F.single.cutter
    let h := ready F.single S e d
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
  exact mesh_listing (ready F.single S e d) hd n p old cov reg
end SmallCover.Draft.Clip.Position
