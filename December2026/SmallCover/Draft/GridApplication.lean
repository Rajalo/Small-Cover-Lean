import SmallCover.Draft.SplitBudget

/-! Lemmas 17–19 and the physical listing with the ceiling specified in Theorem 13.
The input to each individual split consists of an oriented surface and one plane. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000
open Grid Stars Finset Cursor Scheme
attribute [local irreducible] Grid.zone
section
variable {D : Surface} {P : Set Space} {U : Set Space} {O : Finset (Set Space)}
  {b m : ℕ} {M : Fin m → Grid.Triple}
  (F : Splitter) (S : Simplicial M U) (e : Embedded D) (d : D.material = move M U)
  (n : 0 < D.n) (p : 0 < b)
include F S e d in
theorem split_and_copy (a : Coord) (L : Finset Coord) (hn : 0 < D.n) (hb : 0 < b) :
    let C := F.capper.single.cutter
    let h := ready F.capper.single S e d
    Atoms D.material (address C D) (interpret h) ∧
    (∀ x y : Vertex C D, (x.val,y.val) ∈ edges C D L ↔ x.val.1 ∈ L ∧ y.val.1 ∈ L ∧
      faceEdge D.material (address C D) (interpret h) x y) ∧
    (prepare C D a ≤ unitCost C * sortCost D.n ∧ memory C D a ≤ 4*D.n+183*(C.growth*D.n)) ∧
    records C D L b ≤ capacity C D L.card b ∧
    batchCost C D L b ≤ glueFactor C*b^3*D.n*L.card*lg (b*D.n*L.card) :=
  clip_and_copy F.capper S e d a L hn hb
end

variable {m : ℕ} {M : Fin m → Grid.Triple} {P : Set Space} {D : Surface}

theorem density_pos {ε : ℝ} (h : 0 < ε) (u : ε ≤ 1) : 0 < density ε :=
  (parameters h u h u).2.1

theorem grid_listing (F : Splitter) (S : Simplicial M (interior P)) (e : Embedded D)
    (sz : D.n = m) (n : 0 < m) (reg : closure (interior P) = P)
    {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1)
    (d : D.material = interior (setup M (density_pos pos le) '' P)) {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let b := density ε
    let p := density_pos pos le
    let C := F.capper.single.cutter
    let h := prepared F.capper S p e d
    let f := setup M p
    let Y := f '' P
    let T := delay C m b
    ∃ (_inst : Fintype (Vertex C D)) (G : Atoms (interior Y) (address C D) (interpret h)),
    let s := sortedBlocks (activeBlocks b (address C D))
    let L := arrivals G p s.card
    let job := fun j : Key3 => f.symm '' j.2
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧
      (interior (job j) ∩ (f.symm '' win 0 z)).Nonempty) ∧
    (∀ u, batchCost C D (neighborhood b u) b ≤ haloFactor C*b^6*m*lg (b*m)) ∧
    (∀ i ≤ s.card, three C D b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      (∑ j ∈ Ico (deadline s.card i.val) (r+1), tick C D b (before s j))+1 ≤ T) ∧
    tick C D b (before s s.card)+1 ≤ T ∧
    s.card ≤ 8*O.card ∧ bill C D b s + L.length ≤ O.card*T ∧
    L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P :=
  physical_grid F.capper S (density_pos pos le) e d sz n reg (parameters pos le pos le).2.2.2.1 k old cov

end SmallCover.Draft.Clip.Position
