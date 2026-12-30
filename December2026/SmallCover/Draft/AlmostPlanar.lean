import SmallCover.Draft.RouteDensity
import SmallCover.Draft.Columns

/-! Lemma 35. Construct polygonal almost embeddings from routes in a plane support. Only the general planar graph theorem on almost embeddings and Euler's edge bound are external. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Density
set_option maxHeartbeats 2200000

open Finset Relation Exchange
variable {C V E : Type} [DecidableEq C] [DecidableEq V]

def beam (x y : Plane) (t : ℝ) : Plane :=
  ((1-t)*x.1 + t*y.1,(1-t)*x.2 + t*y.2)
def chain (S : Set Plane) (x y : Plane) :=
  ReflTransGen (fun u v => ∀ t ∈ Set.Icc (0:ℝ) 1, beam u v t ∈ S) x y

/-- The image of each induced subgraph in a plane drawing.
Choosing its vertices and the polygonal images of all edges between
them satisfies these conditions, with unused vertices placed separately. -/
structure Drawing (G : C → C → Prop) where
  pos : C → Plane
  inj : Function.Injective pos
  image : Finset C → Set Plane
  place : ∀ U v, v ∈ U → pos v ∈ image U
  separate : ∀ U W, Disjoint U W → Disjoint (image U) (image W)
  edge : ∀ U x y, x ∈ U → y ∈ U → G x y → chain (image U) (pos x) (pos y)

/-- External theorem in the almost-embedding formulation, followed by
the weak Euler bound. The endpoints are distinct, unordered pairs are
unique, independent edges have disjoint images and no third vertex
lies on an edge. All quantifiers are over arbitrary finite graphs. -/
def AlmostEuler : Prop :=
  ∀ (V E : Type) [DecidableEq V] (T : Finset V) (F : Finset E)
    (p : V → Plane) (a b : E → V) (S : E → Set Plane),
    Function.Injective p →
    (∀ e ∈ F, a e ≠ b e) →
    Function.Injective (fun e => ({a e,b e} : Finset V)) →
    (∀ e ∈ F, a e ∈ T ∧ b e ∈ T) →
    (∀ e ∈ F, p (a e) ∈ S e ∧ p (b e) ∈ S e ∧ chain (S e) (p (a e)) (p (b e))) →
    (∀ e ∈ F, ∀ v ∈ T, v ∉ ({a e,b e} : Finset V) → p v ∉ S e) →
    (∀ e ∈ F, ∀ f ∈ F, Disjoint ({a e,b e} : Finset V) {a f,b f} →
      Disjoint (S e) (S f)) → F.card ≤ 3*T.card

variable {G : C → C → Prop} {N : Set (Finset C)} {r d : ℕ}

omit [DecidableEq C] in
theorem Drawing.follow (D : Drawing G) {U : Finset C} {x y : C} (g : route G U x y) :
    chain (D.image U) (D.pos x) (D.pos y) := by
  induction g with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (D.edge U _ _ e.2.1 e.2.2 e.1)

omit [DecidableEq C] in
theorem active_ends {U : Finset C} {x y : C} (g : route G U x y) :
    x = y ∨ x ∈ U ∧ y ∈ U := by
  induction g with
  | refl => exact .inl rfl
  | tail _ e ih =>
    right
    exact ⟨ih.elim (fun h => h.symm ▸ e.2.1) And.left,e.2.2⟩

omit [DecidableEq C] in
theorem planar_routes (external : AlmostEuler) (D : Drawing G) : RouteSparsity G V E := by
  intro T F pt a b Z inj loop simple ends paths third apart
  apply external V E T F (D.pos ∘ pt) a b (D.image ∘ Z) (D.inj.comp inj) loop simple ends
  · intro e he
    obtain ⟨x,y⟩ := (active_ends (paths e he)).resolve_left (fun h => loop e he (inj h))
    exact ⟨D.place _ _ x,D.place _ _ y,D.follow (paths e he)⟩
  · intro e he v hv ne h
    have out := third e he v hv ne
    have dis : Disjoint (Z e) {pt v} := by simp [out]
    exact Set.disjoint_left.mp (D.separate _ _ dis) h (D.place _ _ (mem_singleton_self _))
  · exact fun e he f hf g => D.separate _ _ (apart e he f hf g)

def PlaneSupports (N : Set (Finset C)) :=
  ∀ R : Finset C, ∃ G, Supports N R G ∧ Nonempty (Drawing G)

theorem planar_density [Fintype V] [Fintype E] (external : AlmostEuler)
    (J : Shallow N V E r) (rank : rankAtMost N d) (sup : PlaneSupports N) :
    (Fintype.card E:ℝ) ≤ 3 * Real.exp 1 * ((((2*r+1)*d:ℕ):ℝ)+1) * Fintype.card V := by
  apply support_minor_bound J rank
  intro U
  obtain ⟨G,g,⟨D⟩⟩ := sup U
  exact ⟨G,g,planar_routes external D⟩

end SmallCover.Draft.Density
