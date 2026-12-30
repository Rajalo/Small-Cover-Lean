import SmallCover.Draft.AlmostPlanar
import SmallCover.Draft.Atoms

/-! Lemma 34. Incidence transfer from the representation lemma to the two published discrete theorems. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
set_option maxHeartbeats 2200000

open Finset Relation Density Grid
abbrev XY := Pt 2
def atPoint {C : Type} [Fintype C] (R : C → Set XY) (x : XY) :=
  sigOf (fun i p => p ∈ R i) x
def hits {C : Type} (R : C → Set XY) (Y : Set XY) (A : Finset C) :=
  ∀ x ∈ Y, ∃ c ∈ A, x ∈ R c
/-- The region class is the common output and input of the cited results.
It need not be recognized by the algorithm. -/
abbrev RegionClass := (I : Type) → (I → Set XY) → Prop
def Hereditary (K : RegionClass) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] {R : I → Set XY}, K I R →
    ∀ e : J ↪ I, K J (R ∘ e)

/-- Raman and Ray, in the dual formulation. The graph is on a
subfamily and incidence is queried at arbitrary points of the plane. -/
def DualSupport (K : RegionClass) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (R : I → Set XY), K I R →
    ∀ T : Finset I, ∃ G : I → I → Prop, Nonempty (Drawing G) ∧
    ∀ x : XY, ∀ u ∈ atPoint R x ∩ T, ∀ v ∈ atPoint R x ∩ T,
       ReflTransGen (fun u y => G u y ∧ y ∈ atPoint R x ∩ T) u v

/-- Aamand et al., Lemma 1. The two parts of a swap may overlap. -/
def DiscreteExchange (K : RegionClass) (c : ℝ) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (R : I → Set XY), K I R →
    ∀ Y : Set XY, Y.Finite → ∀ (A B : Finset I), hits R Y A → hits R Y B →
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → (1+γ)*B.card < (A.card:ℝ) →
      ∃ Z W : Finset I, Z ⊆ A ∧ W ⊆ B ∧ Z.card ≤ ⌈c/γ^2⌉₊ ∧
        W.card < Z.card ∧ hits R Y ((A \ Z) ∪ W)

variable {C : Type} [Fintype C] [DecidableEq C] {K : RegionClass} {c : ℝ}
omit [Fintype C] in
theorem cancel_exchange {A Z W : Finset C} (hz : Z ⊆ A) (hlt : W.card < Z.card) :
    Z \ W ⊆ A ∧ Disjoint (W \ A) A ∧ (Z \ W).card ≤ Z.card ∧
    (W \ A).card < (Z \ W).card ∧ (A \ (Z \ W)) ∪ (W \ A) = (A \ Z) ∪ W := by
  refine ⟨sdiff_subset.trans hz,sdiff_disjoint,card_le_card sdiff_subset,?_,?_⟩
  · have h := card_le_card (show Z ∩ W ⊆ W ∩ A from fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).2,hz (mem_inter.mp hx).1⟩)
    have := card_sdiff_add_card_inter Z W
    have := card_sdiff_add_card_inter W A
    omega
  · ext i
    simp only [mem_union, mem_sdiff]
    tauto

omit [DecidableEq C] in
theorem choose_patterns {X : Type} (f : X → Finset C) (D : Set X)
    (R : C → Set XY) (rep : ∀ x ∈ D, ∃ y, f x = atPoint R y) :
    ∃ Y : Set XY, Y.Finite ∧ f '' D = atPoint R '' Y := by
  have h (u : ↥(f '' D)) : ∃ y, u.val = atPoint R y := by
    obtain ⟨_,x,hx,rfl⟩ := u
    exact rep x hx
  choose g hg using h
  refine ⟨Set.range g,Set.finite_range _,?_⟩
  ext u
  constructor
  · intro hu
    exact ⟨_,Set.mem_range_self (f:=g) ⟨u,hu⟩,(hg ⟨u,hu⟩).symm⟩
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    rw [← hg]
    exact v.property

def ExchangeBound (N : Set (Finset C)) (c : ℝ) :=
  ∀ γ : ℝ, 0 < γ → γ ≤ 1 → ∀ A B : Finset C, feasible N A → feasible N B →
    (1+γ)*B.card < (A.card:ℝ) → ∃ S, Move N ⌈c/γ^2⌉₊ A S

theorem discrete_transfer (s : DualSupport K) (d : DiscreteExchange K c)
    {R : C → Set XY} (k : K C R) {Y : Set XY} (hy : Y.Finite) :
    PlaneSupports (atPoint R '' Y) ∧ ExchangeBound (atPoint R '' Y) c := by
  constructor
  · intro T
    obtain ⟨G,D,h⟩ := s R k T
    refine ⟨G,?_,D⟩
    rintro _ ⟨x,_,rfl⟩
    exact h x
  · intro γ hp hu A B ha hb hlt
    have w := (witnesses (fun i x => x ∈ R i) Y).2
    obtain ⟨Z,W,hz,_,hs,hl,h⟩ := d R k Y hy A B ((w A).mp ha) ((w B).mp hb) γ hp hu hlt
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := cancel_exchange hz hl
    refine ⟨_,_,_,h₁,h₂,h₃.trans hs,h₄,(formula _ _ _ _).mpr ?_,rfl⟩
    rw [h₅]
    exact (w _).mpr h

end SmallCover.Draft.Exchange
