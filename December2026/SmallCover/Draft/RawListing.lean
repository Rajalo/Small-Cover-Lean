import SmallCover.Draft.RawZoom

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

open Scheme Cursor
open Finset
attribute [local irreducible] Grid.zone
variable {m b : ℕ} {M : Fin m → Grid.Triple} {P : Set Space}

def input (M : Fin m → Grid.Triple) : List Facet :=
  (List.finRange m).map fun i =>
    (Fans.pt (M i 0),Fans.pt (M i 1),Fans.pt (M i 2))

variable (J : Separation) (V : Divergence) (raw : Sheet (interior P) (input M)) (p : 0 < b)

def start : Surface := build J (transform (translation M b) p raw) V
theorem start_ok : Embedded (start J V raw p) := correct J V _
theorem size : (start J V raw p).n = m := by
  change ((input M).map (push (translation M b) p)).length = m
  simp [input]
theorem material : (start J V raw p).material = interior (setup M p '' P) :=
  (setup M p).image_interior _

/-- Construct both the initial surface and the one-plane operations from
oriented lists. All grid results concern the same physical input. -/
theorem listing (T : Routine) (J : Separation) (V : Divergence) (S : Simplicial M (interior P))
    (raw : Sheet (interior P) (input M)) (n : 0 < m) (reg : closure (interior P) = P)
    {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1)
    {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let b := density ε
    let p := density_pos pos le
    let D := start J V raw p
    let e := start_ok J V raw p
    let d := material J V raw p
    let F := T.clip J V
    let C := F.both.single.cutter
    let h := prepared_single F.both.single S p e d
    let f := setup M p
    let Y := f '' P
    let delayBound := delay C m b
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
      (∑ j ∈ Ico (deadline s.card i.val) (r+1), tick C D b (before s j))+1 ≤ delayBound) ∧
    tick C D b (before s s.card)+1 ≤ delayBound ∧
    s.card ≤ 8*O.card ∧ bill C D b s + L.length ≤ O.card*delayBound ∧
    L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P :=
  independent_listing (T.clip J V) S (start_ok J V raw (density_pos pos le))
    (size J V raw _) n reg pos le (material J V raw _) k old cov

end SmallCover.Draft.Clip.Position.Raw
