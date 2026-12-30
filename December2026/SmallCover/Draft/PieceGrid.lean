import SmallCover.Draft.PieceReading
import SmallCover.Draft.PanelBound

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Material
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

open Set Grid Stars Stars.Fans Scheme Panels Panels.View
open Clip Clip.Cursor Clip.Position Events Ray
variable {J : Type} [Fintype J] {P : Set Space} {b : ℕ}

attribute [local irreducible] Grid.zone

def GridOutput (V : View J) (p : 0 < b) (P : Set Space) (ε : ℝ) (K : ℕ) : Prop :=
  let f := zoom (0:Space) p
  let Y := f '' P
  let n := Fintype.card J
  ∃ (_inst : Fintype V.Vertex) (G : Atoms (interior Y) V.address V.patch),
    let s := sortedBlocks (activeBlocks b V.address)
    let L := arrivals G p s.card
    let job := fun j : Key3 => f.symm '' j.2
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧
      (interior (job j) ∩ (f.symm '' win 0 z)).Nonempty) ∧
    (∀ u, words n * sortCost (V.arrays (neighborhood b u) b) ≤ visitCost n b) ∧
    (∀ i ≤ s.card, V.nextBlock b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      (r+1-deadline s.card i.val)*visitCost n b + words n ≤ releaseCost n b) ∧
    s.card ≤ 8*K ∧ total n b s.card L.length ≤ K*releaseCost n b ∧
    L.length ≤ (b+1)^3*K ∧ (∀ j ∈ L, Piece P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P ∧
    (∀ j ∈ L, ∃! v : V.Job b, V.readJob b v = j) ∧
    (∀ v : V.Job b, Complex3.MeshOf (V.render b v) (V.readJob b v).2 ∧
      (V.render b v).length ≤ cap n ^ 3)

theorem grid_output {V : View J} {p : 0 < b} {ε : ℝ} {k : ℕ}
    (cl : IsClosed P) (h : V.describes (interior (zoom 0 p '' P)))
    (l : Listing V p P ε k) : GridOutput V p P ε k := by
  obtain ⟨inst,G,o,s,t,n,w,f,c,a,r,g,u,v,z⟩ := l
  letI := inst
  refine ⟨inst,G,o,s,t,n,w,f,c,a,r,?_,u,v,z⟩
  intro j m
  obtain ⟨x,e,_⟩ := v j m
  apply connected _ (g j m) cl
  rw [← e]
  exact output_grid h p x

/-- Section 4 with polyhedral outputs, against the larger family
of benchmarks satisfying the connected open set requirement. -/
theorem grid {n : ℕ} [NeZero n] {M : Fin n → Grid.Triple}
    (T : Triangulated M (charts '' P)) (co : IsCompact P) (inc : FaceIncidence M)
    {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1) {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let b := density ε
    let p := density_pos pos le
    let V := (mesh M b).opened
    V.describes (interior (zoom 0 p '' P)) ∧ GridOutput V p P ε O.card ∧
      releaseCost n b ≤ (29 * (words n * Panels.View.units n * (Panels.View.units n + 6 + 1))) * b^6 * lg b := by
  intro b p V
  obtain ⟨h,f,g⟩ := section_four T co inc pos le k old cov
  exact ⟨h,grid_output co.isClosed h f,g⟩

end SmallCover.Draft.Material
