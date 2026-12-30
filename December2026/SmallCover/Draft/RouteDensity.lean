import SmallCover.Draft.BranchSets

/-! From supports with sparse independent routes to the explicit
shallow minor density estimate. RouteSparsity isolates the graph drawing
step of the draft (perturbation and strong Hanani--Tutte). -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Density
open Finset Relation Exchange
set_option maxHeartbeats 1400000
variable {C V E : Type*} [DecidableEq C] {N : Set (Finset C)}
  {X Y U W R : Finset C} {x y z : C} {m n r d : ℕ}

variable [DecidableEq V]

/-- A graph drawing input. Routes for edges without a common endpoint
must stay in disjoint vertex sets. No route may use the center of a
nonincident vertex. Edges with a common endpoint may overlap. -/
def RouteSparsity (G : C → C → Prop) (V E : Type*) [DecidableEq V] :=
  ∀ (T : Finset V) (F : Finset E) (pt : V → C) (a b : E → V) (zone : E → Finset C),
    Function.Injective pt →
    (∀ e ∈ F, a e ≠ b e) →
    Function.Injective (fun e => ({a e,b e} : Finset V)) →
    (∀ e ∈ F, a e ∈ T ∧ b e ∈ T) →
    (∀ e ∈ F, route G (zone e) (pt (a e)) (pt (b e))) →
    (∀ e ∈ F, ∀ v ∈ T, v ∉ ({a e,b e} : Finset V) → pt v ∉ zone e) →
    (∀ e ∈ F, ∀ f ∈ F, Disjoint ({a e,b e} : Finset V) {a f,b f} →
      Disjoint (zone e) (zone f)) → F.card ≤ 3*T.card

variable [Fintype V] [Fintype E]

def SparseSupports (N : Set (Finset C)) (V E : Type*) [DecidableEq V] :=
  ∀ R : Finset C, ∃ G, Supports N R G ∧ RouteSparsity G V E

theorem routed_count (J : Shallow N V E r)
    (supports : SparseSupports N V E) (W : E → Finset C)
    (paths : ∀ e, ∃ n, Walk N (J.zone e) (J.center (J.src e)) (J.center (J.dst e)) n (W e))
    (f : V → Bool) :
    (univ.filter fun e => Event (J.ends e) (J.other e (W e)) f).card ≤
      3 * (univ.filter fun v => f v = true).card := by
  let T := univ.filter fun v => f v = true
  obtain ⟨G,sup,draw⟩ := supports (T.biUnion J.sets)
  have inj : Function.Injective J.center := by
    intro a b eq
    by_contra ne
    exact disjoint_left.mp (J.apart a b ne) (J.radius a).1 (eq.symm ▸ (J.radius b).1)
  refine draw T _ J.center J.src J.dst J.zone inj (fun e _ => J.distinct e) J.simple ?_ ?_
    (fun e _ v _ => J.no_third e v) (fun e _ t _ => J.zone_disjoint e t)
  · intro e he
    have g := (mem_filter.mp he).2
    exact ⟨mem_filter.mpr ⟨mem_univ _,(g _).1 (by simp [Shallow.ends])⟩,
      mem_filter.mpr ⟨mem_univ _,(g _).1 (by simp [Shallow.ends])⟩⟩
  intro e he
  obtain ⟨_,p⟩ := paths e
  obtain ⟨sub,clean⟩ := J.clear e (W e) f (mem_filter.mp he).2
  exact p.follow sub sup clean

theorem support_minor_bound (J : Shallow N V E r) (rank : rankAtMost N d)
    (supports : SparseSupports N V E) :
    (Fintype.card E:ℝ) ≤ 3 * Real.exp 1 * ((((2*r+1)*d:ℕ):ℝ)+1) * Fintype.card V := by
  choose length hl W walks using J.witnesses
  apply minor_density ((2*r+1)*d) J.ends (fun e => J.other e (W e))
  · exact fun e => card_pair (J.distinct e)
  · intro e
    exact (J.other_count e _).trans (((walks e).volume rank).trans (Nat.mul_le_mul_right d (hl e)))
  · exact fun _ => disjoint_left.mpr (fun _ h g => (mem_filter.mp g).2.1 h)
  · exact routed_count J supports W (fun e => ⟨_,walks e⟩)

end SmallCover.Draft.Density
