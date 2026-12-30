import SmallCover.Draft.ClosedClip

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

open Scheme Cursor Finset
attribute [local irreducible] Grid.zone
variable {m b K : ℕ} {M : Fin m → Grid.Triple} {P : Set Space}

def warm (m : ℕ) := 1024 * sortCost m
def budget (C : Cutter) (m b : ℕ) :=
  (1024+(28*factor C+1)+haloFactor C)*baseTime m b

theorem setup_allowance (C : Cutter) (p : 0 < b) (m : ℕ) :
    warm m + delay C m b ≤ budget C m b ∧
    warm m + haloFactor C*b^6*m*lg (b*m) ≤ budget C m b := by
  have h := Nat.mul_le_mul_left 1024 (base_dom p m)
  rw [budget,add_mul,add_mul]
  constructor
  · exact (Nat.add_le_add_right h _).trans (Nat.le_add_right _ _)
  rw [mul_assoc,mul_assoc,← mul_assoc (b^6)]
  exact Nat.add_le_add (h.trans (Nat.le_add_right _ _)) le_rfl

theorem all_cost {w} (C : Cutter) (p : 0 < b) (k : 0 < K)
    (t : w ≤ K*delay C m b) : warm m + w ≤ K*budget C m b := by
  have h := Nat.mul_le_mul_left K (setup_allowance C p m).1
  rw [mul_add] at h
  exact (Nat.add_le_add (Nat.le_mul_of_pos_left _ k) t).trans h

/-- Omit the global sort in the linear initialization. This bound counts
the entire sorting and shell reconstruction tariff even at a cold query,
at every release interval, and once in the total. -/
theorem physical (A : ClosedClip) (J : Separation) (V : Divergence) (S : Simplicial M (interior P))
    (raw : Sheet (interior P) (input M)) (n : 0 < m) (reg : closure (interior P) = P)
    {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1)
    {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let b := density ε
    let p := density_pos pos le
    let D := start J V raw p
    let e := start_ok J V raw p
    let d := material J V raw p
    let F := (routine A J V).clip J V
    let C := F.both.single.cutter
    let h := prepared_single F.both.single S p e d
    let f := setup M p
    let Y := f '' P
    let delayBound := budget C m b
    Expr (Grid.input (allFaces (rescale b ∘ M))) (meshRadix (allFaces (rescale b ∘ M))) (24840*m+1) ∧
    ∃ (_inst : Fintype (Vertex C D)) (G : Atoms (interior Y) (address C D) (interpret h)),
    let s := sortedBlocks (activeBlocks b (address C D))
    let L := arrivals G p s.card
    let job := fun j : Key3 => f.symm '' j.2
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧
      (interior (job j) ∩ (f.symm '' win 0 z)).Nonempty) ∧
    (∀ u, warm m + batchCost C D (neighborhood b u) b ≤ delayBound) ∧
    (∀ i ≤ s.card, three C D b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      warm m + ((∑ j ∈ Ico (deadline s.card i.val) (r+1), tick C D b (before s j))+1) ≤ delayBound) ∧
    warm m + (tick C D b (before s s.card)+1) ≤ delayBound ∧
    s.card ≤ 8*O.card ∧ warm m + (bill C D b s + L.length) ≤ O.card*delayBound ∧
    L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P :=
by
  intro b p D e d F C h f Y delayBound
  refine ⟨shift_cost _,?_⟩
  obtain ⟨inst,G,v,u,g,j,t,w,q,z,l,y⟩ :=
    listing (routine A J V) J V S raw n reg pos le k old cov
  have first := setup_allowance C p m
  refine ⟨inst,G,v,fun a => (Nat.add_le_add_left (u a) _).trans first.2,g,j,t,?_,
    (Nat.add_le_add_left q _).trans first.1,z,all_cost C p k l,y⟩
  intro i
  exact ⟨(w i).1,(Nat.add_le_add_left (w i).2 _).trans first.1⟩

end SmallCover.Draft.Clip.Position.Raw

