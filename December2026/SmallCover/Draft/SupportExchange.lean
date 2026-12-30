import SmallCover.Draft.Exchange

/-! Finite supports and legal replacements for Lemma 34. Red vertices
are used only by the current cover. Blue vertices are used only by its
comparator. An improving move deletes the internal red vertices of one
piece and inserts all blue vertices of that piece, including its boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
open Finset Relation
set_option maxHeartbeats 1200000
variable {C : Type*} [DecidableEq C] {A B R : Finset C} {N : Set (Finset C)}
  {G : C → C → Prop} {b n : ℕ}

def changed (A B : Finset C) := (A \ B) ∪ (B \ A)

/-- Each witness induces a connected graph on the selected candidates
incident to it, with no condition on an empty set of candidates. -/
def Supports (N : Set (Finset C)) (R : Finset C) (G : C → C → Prop) :=
  ∀ F ∈ N, ∀ u ∈ F ∩ R, ∀ v ∈ F ∩ R,
    ReflTransGen (fun x y => G x y ∧ y ∈ F ∩ R) u v

structure Division (R : Finset C) (G : C → C → Prop) (n b : ℕ) where
  part : Fin n → Finset C
  inner : Fin n → Finset C
  cover : ∀ v ∈ R, ∃ i, v ∈ part i
  small : ∀ i, (part i).card ≤ b
  nested : ∀ i, inner i ⊆ part i
  separate : ∀ i j, i ≠ j → Disjoint (inner i) (inner j)
  closed : ∀ i, ∀ u ∈ inner i, ∀ v ∈ R, G u v → v ∈ part i

theorem supported_swap (left : feasible N A) (right : feasible N B)
    (sup : Supports N (changed A B) G) (D : Division (changed A B) G n b)
    (i : Fin n) :
    accepts N A (D.inner i ∩ (A \ B)) (D.part i ∩ (B \ A)) := by
  intro F hF
  by_contra fail
  have lost (u : C) (hu : u ∈ F) (x : u ∈ A) : u ∈ D.inner i ∩ (A \ B) := by
    by_contra g
    exact fail ⟨u,hu,.inr ⟨x,g⟩⟩
  obtain ⟨u,hu,x⟩ := left F hF
  obtain ⟨v,hv,y⟩ := right F hF
  have red := lost u hu x
  have blue : v ∈ B \ A := mem_sdiff.mpr ⟨y,fun g =>
    (mem_sdiff.mp (mem_inter.mp (lost v hv g)).2).2 y⟩
  have start : u ∈ F ∩ changed A B :=
    mem_inter.mpr ⟨hu,mem_union.mpr (.inl (mem_inter.mp red).2)⟩
  have last : v ∈ F ∩ changed A B :=
    mem_inter.mpr ⟨hv,mem_union.mpr (.inr blue)⟩
  have stay (z : C) (path : ReflTransGen
      (fun a c => G a c ∧ c ∈ F ∩ changed A B) u z) : z ∈ D.inner i := by
    induction path with
    | refl => exact (mem_inter.mp red).1
    | @tail a c _ edge ih =>
      obtain ⟨cf,cr⟩ := mem_inter.mp edge.2
      have cp := D.closed i a ih c cr edge.1
      rcases mem_union.mp cr with r|w
      · exact (mem_inter.mp (lost c cf (mem_sdiff.mp r).1)).1
      · exact False.elim (fail ⟨c,cf,.inl (mem_inter.mpr ⟨cp,w⟩)⟩)
  exact fail ⟨v,hv,.inl (mem_inter.mpr ⟨D.nested i (stay v (sup F hF u start v last)),blue⟩)⟩

theorem profitable (left : feasible N A) (right : feasible N B)
    (sup : Supports N (changed A B) G) (D : Division (changed A B) G n b)
    (i : Fin n) (g : (D.part i ∩ (B \ A)).card < (D.inner i ∩ (A \ B)).card) :
    ∃ T, Move N b A T := by
  refine ⟨_,_,_,?_,?_,?_,g,supported_swap left right sup D i,rfl⟩
  · exact fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).1
  · exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp h).2).2
  · exact (card_le_card (fun _ h => D.nested i (mem_inter.mp h).1)).trans (D.small i)

end SmallCover.Draft.Exchange
