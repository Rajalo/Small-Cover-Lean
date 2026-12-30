import SmallCover.Draft.Density
import SmallCover.Draft.SupportExchange

/-! Witness-labelled walks for Lemma 35. The last argument records
all vertices of every witness used, including vertices outside the walk.
This distinguishes the branch vertices traversed from possible blockers. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Density
open Finset Relation Exchange
set_option maxHeartbeats 1400000
variable {C V E : Type*} [DecidableEq C] {N : Set (Finset C)}
  {X Y U W R : Finset C} {x y z : C} {m n r d : ℕ}

def rankAtMost (N : Set (Finset C)) (d : ℕ) := ∀ F ∈ N, F.card ≤ d

inductive Walk (N : Set (Finset C)) (X : Finset C) : C → C → ℕ → Finset C → Prop where
  | nil (x : C) (hx : x ∈ X) : Walk N X x x 0 ∅
  | more {x y z : C} {n : ℕ} {W F : Finset C} (p : Walk N X x y n W)
      (hz : z ∈ X) (hf : F ∈ N) (u : y ∈ F) (v : z ∈ F) :
      Walk N X x z (n+1) (W ∪ F)

theorem Walk.last (w : Walk N X x y n W) : y ∈ X := by
  cases w with
  | nil h => exact h
  | more _ h => exact h

theorem Walk.widen (w : Walk N X x y n W) (s : X ⊆ Y) : Walk N Y x y n W := by
  induction w with
  | nil h => exact .nil _ (s h)
  | more _ hz hf u v ih => exact .more ih (s hz) hf u v

theorem Walk.join (p : Walk N X x y m U) (q : Walk N X y z n W) :
    Walk N X x z (m+n) (U ∪ W) := by
  induction q with
  | nil => simpa using p
  | more _ hz hf u v ih =>
    rw [← union_assoc,← Nat.add_assoc]
    exact .more ih hz hf u v

theorem Walk.reverse (p : Walk N X x y m U) : Walk N X y x m U := by
  induction p with
  | nil h => exact .nil _ h
  | @more y z n W F p hz hf u v ih =>
    have w := (Walk.more (Walk.nil z hz) p.last hf v u).join ih
    simpa only [empty_union,Nat.zero_add,Nat.add_comm 1,union_comm F W] using w

theorem Walk.volume (p : Walk N X x y m U) (rank : rankAtMost N d) : U.card ≤ m*d := by
  induction p with
  | nil => simp
  | @more _ _ _ W F _ _ hf _ _ ih =>
    rw [Nat.add_mul,one_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ih (rank F hf))

def route (G : C → C → Prop) (X : Finset C) (x y : C) :=
  ReflTransGen (fun u v => G u v ∧ u ∈ X ∧ v ∈ X) x y

theorem Walk.follow (p : Walk N X x y m U) (sub : X ⊆ R) {G : C → C → Prop}
    (sup : Supports N R G) (clear : U ∩ R ⊆ X) : route G X x y := by
  induction p with
  | nil => exact .refl
  | @more y z n W F p hz hf u v ih =>
    have a : W ∩ R ⊆ X := fun _ w => clear (mem_inter.mpr
      ⟨mem_union.mpr (.inl (mem_inter.mp w).1),(mem_inter.mp w).2⟩)
    have b : F ∩ R ⊆ X := fun _ w => clear (mem_inter.mpr
      ⟨mem_union.mpr (.inr (mem_inter.mp w).1),(mem_inter.mp w).2⟩)
    have path := sup F hf y (mem_inter.mpr ⟨u,sub p.last⟩) z (mem_inter.mpr ⟨v,sub hz⟩)
    have stay (t : C) (q : ReflTransGen (fun s t => G s t ∧ t ∈ F ∩ R) y t) :
        route G X y t ∧ t ∈ X := by
      induction q with
      | refl => exact ⟨.refl,p.last⟩
      | tail _ e g => exact ⟨g.1.tail ⟨e.1,g.2,b e.2⟩,b e.2⟩
    exact ReflTransGen.trans (ih a) (stay z path).1

def radiusAtMost (N : Set (Finset C)) (X : Finset C) (x : C) (r : ℕ) :=
  x ∈ X ∧ ∀ y ∈ X, ∃ n ≤ r, ∃ W, Walk N X x y n W

theorem witness_bridge {u v : C} (a : radiusAtMost N X u r) (b : radiusAtMost N Y v r)
    (edge : ∃ x ∈ X, ∃ y ∈ Y, ∃ F ∈ N, x ∈ F ∧ y ∈ F) :
    ∃ n ≤ 2*r+1, ∃ W, Walk N (X ∪ Y) u v n W := by
  obtain ⟨s,hs,t,ht,F,hF,xs,yt⟩ := edge
  obtain ⟨l,hl,A,p⟩ := a.2 s hs
  obtain ⟨m,hm,B,q⟩ := b.2 t ht
  have left := (p.widen (show X ⊆ X ∪ Y from subset_union_left)).more
    (mem_union.mpr (.inr ht)) hF xs yt
  exact ⟨l+1+m,by omega,_,left.join (q.reverse.widen subset_union_right)⟩

end SmallCover.Draft.Density
