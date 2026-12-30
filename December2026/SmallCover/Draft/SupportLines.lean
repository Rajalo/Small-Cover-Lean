import SmallCover.Draft.PrintedPolygons

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events
open Exchange Density Relation

/-! The straight-line form of a finite planar support. Isolated vertices
are permitted. Disjoint induced subgraphs have disjoint drawings. -/
variable {I : Type} {G : I → I → Prop}
def line (x y : Plane) := beam x y '' Icc (0:ℝ) 1

structure Lines (G : I → I → Prop) where
  p : I → Plane
  inj : Function.Injective p
  avoids : ∀ i j, G i j → ∀ k, k ≠ i → k ≠ j → p k ∉ line (p i) (p j)
  dis : ∀ i j k l, G i j → G k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
    Disjoint (line (p i) (p j)) (line (p k) (p l))

def Lines.trace (D : Lines G) (U : Finset I) : Set Plane :=
  {x | (∃ i ∈ U, D.p i = x) ∨ ∃ i ∈ U, ∃ j ∈ U, G i j ∧ x ∈ line (D.p i) (D.p j)}
def Lines.drawing (D : Lines G) : Drawing G where
  pos := D.p
  inj := D.inj
  image := D.trace
  place _ i m := Or.inl ⟨i,m,rfl⟩
  separate U W d := by
    have ne (i) (a : i ∈ U) (j) (b : j ∈ W) : i ≠ j := by
      rintro rfl
      exact Finset.disjoint_left.mp d a b
    apply disjoint_left.mpr
    rintro x (⟨i,h,rfl⟩|⟨i,h,j,g,m,r⟩) (⟨k,u,e⟩|⟨k,u,l,v,f,s⟩)
    · exact ne i h k u (D.inj e.symm)
    · exact D.avoids _ _ f i (ne i h k u) (ne i h l v) s
    · rw [← e] at r
      exact D.avoids _ _ m k (Ne.symm (ne i h k u)) (Ne.symm (ne j g k u)) r
    exact disjoint_left.mp (D.dis i j k l m f (ne i h k u) (ne i h l v)
      (ne j g k u) (ne j g l v)) r s
  edge U i j h k g :=
    ReflTransGen.single (fun t ht => Or.inr ⟨i,h,j,k,g,mem_image_of_mem _ ht⟩)

/-- Based loops contract through loops with the same base point.
The modified regions in the cited overlay lemma need no straight-edge
presentation. The input polygon still has its finite straight boundary. -/
def contracts (R : Set XY) :=
  ∀ γ : ℝ → XY, ContinuousOn γ (Icc 0 1) → MapsTo γ (Icc 0 1) R → γ 0 = γ 1 →
    ∃ h : ℝ × ℝ → XY, ContinuousOn h (Icc 0 1 ×ˢ Icc 0 1) ∧
      MapsTo h (Icc 0 1 ×ˢ Icc 0 1) R ∧
      (∀ t ∈ Icc (0:ℝ) 1, h (t,0) = γ t ∧ h (t,1) = γ 0) ∧
      (∀ s ∈ Icc (0:ℝ) 1, h (0,s) = γ 0 ∧ h (1,s) = γ 0)

structure SimpleRegion (R : Set XY) : Prop where
  compact : IsCompact R
  paths : IsPathConnected R
  loops : contracts R

/-- At an isolated crossing each boundary accumulates in the
interior and in the exterior of the other. -/
def passes (A B : Set XY) (x : XY) :=
  x ∈ closure (frontier A ∩ interior B) ∧ x ∈ closure (frontier A ∩ Bᶜ)

def Proper : RegionClass := fun I R =>
  Function.Injective R ∧ (∀ i, SimpleRegion (R i)) ∧ ∀ i j : I, i ≠ j →
    IsPreconnected (R i \ R j) ∧ (frontier (R i) ∩ frontier (R j)).Finite ∧
      ∀ x ∈ frontier (R i) ∩ frontier (R j), passes (R i) (R j) x
def Weak : RegionClass := fun I R =>
  Function.Injective R ∧ (∀ i, SimpleRegion (R i)) ∧ ∀ i j : I, i ≠ j →
    IsConnected (R i \ R j) ∨ IsConnected (R j \ R i)

theorem hereditary : Hereditary Proper := by
  intro I J _ _ R h e
  exact ⟨h.1.comp e.injective,fun j => h.2.1 (e j),
    fun i j n => h.2.2 _ _ (fun g => n (e.injective g))⟩
theorem weaker {R : I → Set XY} (h : Proper I R) : Weak I R := by
  refine ⟨h.1,h.2.1,fun i j ne => ?_⟩
  by_cases e : (R i \ R j).Nonempty
  · exact Or.inl ⟨e,(h.2.2 i j ne).1⟩
  have t : (R j \ R i).Nonempty := by
    by_contra k
    exact ne (h.1 (Subset.antisymm (fun x hx => by_contradiction fun n => e ⟨x,hx,n⟩)
      (fun x hx => by_contradiction fun n => k ⟨x,hx,n⟩)))
  exact Or.inr ⟨t,(h.2.2 j i (Ne.symm ne)).1⟩

end SmallCover.Draft.Scheme.Citations
