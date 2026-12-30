import SmallCover.Draft.SupportLines

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events
open Exchange Density Relation

open Metric
variable {I : Type} [Fintype I] {R : I → Set XY} {Y : Set XY}

/-- A point on one or several region boundaries must still be included
in each closed incident region. Give it a disjoint small closed square. -/
theorem squares (k : Weak I R) (fin : Y.Finite) :
    ∃ r : XY → ℝ, (∀ x ∈ Y, 0 < r x) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Disjoint (closedBall x (r x)) (closedBall y (r y))) ∧
      ∀ x ∈ Y, ∀ i, (R i ∩ closedBall x (r x)).Nonempty ↔ x ∈ R i := by
  let bad := fun (x : XY) => (Y \ {x}) ∪ ⋃ i ∈ Finset.univ.filter (fun i => x ∉ R i), R i
  have small (x) : ∃ s, 0 < s ∧ closedBall x s ⊆ (bad x)ᶜ := by
    have c : IsClosed (bad x) := (fin.diff (t:={x})).isClosed.union
      (isClosed_biUnion_finset (fun i _ => (k.2.1 i).compact.isClosed))
    have v : x ∈ (bad x)ᶜ := by
      rintro (h|h)
      · exact h.2 (mem_singleton _)
      obtain ⟨i,m,t⟩ := mem_iUnion₂.mp h
      exact (Finset.mem_filter.mp m).2 t
    exact nhds_basis_closedBall.mem_iff.mp (c.isOpen_compl.mem_nhds v)
  choose s p safe using small
  refine ⟨fun x => s x/2,fun x _ => half_pos (p x),?_,?_⟩
  · intro x hx y hy ne
    have g : s x < dist x y := by
      apply lt_of_not_ge
      intro u
      exact safe x (mem_closedBall.mpr (by rwa [dist_comm])) (Or.inl ⟨hy,Ne.symm ne⟩)
    have h : s y < dist x y := by
      apply lt_of_not_ge
      intro u
      exact safe y (mem_closedBall.mpr u) (Or.inl ⟨hx,ne⟩)
    apply disjoint_left.mpr
    intro z a b
    have t := mem_closedBall.mp a
    have v := mem_closedBall.mp b
    rw [dist_comm] at t
    linarith [dist_triangle x z y]
  intro x _ i
  constructor
  · rintro ⟨z,m,l⟩
    by_contra n
    have small' : z ∈ closedBall x (s x) :=
      mem_closedBall.mpr ((mem_closedBall.mp l).trans (by linarith [p x]))
    exact safe x small' (Or.inr (mem_iUnion₂.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,n⟩,m⟩))
  exact fun h => ⟨x,h,mem_closedBall_self (half_pos (p x)).le⟩

/-- Plane case of intersection support for two simply connected
weakly non-piercing families. Only the first family has arbitrary
regions. The second consists of disjoint positive-radius squares.
Vertices outside T can be added as isolated vertices before drawing. -/
def SquareSupport :=
  ∀ {C : Type} [Fintype C] [DecidableEq C] (R : C → Set XY), Weak C R →
    ∀ (T : Finset C) (Y : Set XY), Y.Finite → ∀ (r : XY → ℝ), (∀ x ∈ Y, 0 < r x) →
    (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → Disjoint (closedBall x (r x)) (closedBall y (r y))) →
    ∃ G : C → C → Prop, Nonempty (Lines G) ∧
      ∀ x ∈ Y, ∀ u ∈ T, (R u ∩ closedBall x (r x)).Nonempty →
        ∀ v ∈ T, (R v ∩ closedBall x (r x)).Nonempty →
          ReflTransGen (fun a b => G a b ∧ b ∈ T ∧ (R b ∩ closedBall x (r x)).Nonempty) u v
theorem finite (s : SquareSupport) : FiniteSupport Proper := by
  intro C _ _ U k T Y fin
  have w := weaker k
  obtain ⟨r,p,d,eq⟩ := squares w fin
  obtain ⟨G,⟨D⟩,m⟩ := s U w T Y fin r p d
  refine ⟨G,⟨D.drawing⟩,fun x hx u hu v hv => ?_⟩
  have mem (i) : i ∈ atPoint U x ∩ T ↔
      i ∈ T ∧ (U i ∩ closedBall x (r x)).Nonempty := by
    simp [atPoint,sigOf,eq x hx,and_comm]
  simp only [mem] at hu hv ⊢
  exact m x hx u hu.1 hu.2 v hv.1 hv.2

end SmallCover.Draft.Scheme.Citations

