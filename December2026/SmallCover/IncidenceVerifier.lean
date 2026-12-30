import SmallCover.FiniteReachability
import SmallCover.FiniteVerifier

/-! Boolean algorithms on a finite cell-incidence table. Topology appears
only in their correctness proofs, not in the algorithms. A negative answer
returns a cell all of whose points are uncovered; coordinate extraction is
a separate operation. -/
open scoped BigOperators

namespace SmallCover
namespace CellFlags

variable {C I : Type*} [Fintype C] [DecidableEq C] [Fintype I]

def closure (face : C → C → Bool) (marked : C → Bool) (i : C) : Bool :=
  decide (∃ j, marked j = true ∧ face i j = true)

def interior (face : C → C → Bool) (marked : C → Bool) (i : C) : Bool :=
  !(closure face (fun j => !(marked j)) i)

def edge (face : C → C → Bool) (active : C → Bool) (i j : C) : Prop :=
  active i = true ∧ active j = true ∧ face i j = true

instance edgeDecidable (face : C → C → Bool) (active : C → Bool) :
    DecidableRel (edge face active) := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def componentClosure (face : C → C → Bool) (active : C → Bool) (start i : C) : Bool :=
  decide (∃ j, j ∈ finiteReach (edge face active) start (Fintype.card C) ∧ face i j = true)

def covers (demand : C → Bool) (hit : I → C → Bool) : Bool :=
  decide (∀ i, demand i = true → ∃ p, hit p i = true)

def missed (demand : C → Bool) (hit : I → C → Bool) : Finset C :=
  Finset.univ.filter (fun i => demand i = true ∧ ∀ p, hit p i = false)

omit [DecidableEq C] in
theorem missed_empty_iff (demand : C → Bool) (hit : I → C → Bool) :
    missed demand hit = ∅ ↔ covers demand hit = true := by
  simp [missed, covers, Finset.filter_eq_empty_iff]

section Topology
variable {X : Type*} [TopologicalSpace X] (D : CellSystem X C)
  (face : C → C → Bool)
  (hface : ∀ i j, face i j = true ↔ D.region i ⊆ _root_.closure (D.region j))

include hface
omit [DecidableEq C] in
theorem closure_correct (A : Set X) (hA : Cellwise D.region A) (marked : C → Bool)
    (hmarked : ∀ i x, x ∈ D.region i → (marked i = true ↔ x ∈ A))
    {i : C} {x : X} (hx : x ∈ D.region i) :
    closure face marked i = true ↔ x ∈ _root_.closure A := by
  rw [closure, decide_eq_true_eq, D.mem_closure_cellwise A hA hx]
  apply exists_congr
  intro j
  rw [hface i j]
  apply and_congr_left
  intro _
  constructor
  · intro h
    exact ⟨D.base j,D.base_mem j,(hmarked j _ (D.base_mem j)).mp h⟩
  · rintro ⟨y,hy,hyA⟩
    exact (hmarked j y hy).mpr hyA

omit [DecidableEq C] in
theorem interior_correct (A : Set X) (hA : Cellwise D.region A) (marked : C → Bool)
    (hmarked : ∀ i x, x ∈ D.region i → (marked i = true ↔ x ∈ A))
    {i : C} {x : X} (hx : x ∈ D.region i) :
    interior face marked i = true ↔ x ∈ _root_.interior A := by
  have hc := closure_correct D face hface Aᶜ hA.compl (fun j => !(marked j))
    (by
      intro j y hy
      rw [Bool.not_eq_true', ← Bool.not_eq_true, hmarked j y hy]
      rfl) hx
  change (!closure face (fun j => !marked j) i) = true ↔ _
  rw [Bool.not_eq_true', ← Bool.not_eq_true, hc]
  simp only [closure_compl, Set.mem_compl_iff, not_not]

omit [Fintype C] [DecidableEq C] in
theorem edge_correct (A : Set X) (active : C → Bool)
    (hactive : ∀ i x, x ∈ D.region i → (active i = true ↔ x ∈ A)) (i j : C) :
    edge face active i j ↔ CellStep D.region A i j := by
  have he (k : C) : active k = true ↔ CellActive D.region A k := by
    constructor
    · intro h
      exact ⟨D.base k,D.base_mem k,(hactive k _ (D.base_mem k)).mp h⟩
    · rintro ⟨x,hx,hA⟩
      exact (hactive k x hx).mpr hA
  exact and_congr (he i) (and_congr (he j) (hface i j))

theorem componentClosure_correct (A : Set X) (hA : Cellwise D.region A)
    (active : C → Bool)
    (hactive : ∀ i x, x ∈ D.region i → (active i = true ↔ x ∈ A))
    {start i : C} (hs : active start = true) {x : X} (hx : x ∈ D.region i) :
    componentClosure face active start i = true ↔
      x ∈ _root_.closure (connectedComponentIn A (D.base start)) := by
  have hchain (j : C) : Relation.EqvGen (edge face active) start j ↔
      CellChain D.region A start j :=
    ⟨Relation.EqvGen.mono (fun u v => (edge_correct D face hface A active hactive u v).mp),
      Relation.EqvGen.mono (fun u v => (edge_correct D face hface A active hactive u v).mpr)⟩
  have hsA : CellActive D.region A start :=
    ⟨D.base start,D.base_mem start,(hactive start _ (D.base_mem start)).mp hs⟩
  rw [componentClosure, decide_eq_true_eq,
    mem_component_closure_iff_cellChain D.region D.preconnected D.cover D.frontier
      A hA D.base D.base_mem hsA hx]
  exact exists_congr fun j => and_congr
    ((finiteReach_iff (edge face active) start j).trans (hchain j)) (hface i j)

omit hface
omit [DecidableEq C] in
theorem covers_correct (U : Set X) (demand : C → Bool)
    (hdemand : ∀ i x, x ∈ D.region i → (demand i = true ↔ x ∈ U))
    (piece : I → Set X) (hit : I → C → Bool)
    (hhit : ∀ p i x, x ∈ D.region i → (hit p i = true ↔ x ∈ piece p)) :
    covers demand hit = true ↔ ∀ x ∈ U, ∃ p, x ∈ piece p := by
  rw [covers, decide_eq_true_eq]
  constructor
  · intro h x hx
    obtain ⟨i,hi⟩ := D.cover x
    obtain ⟨p,hp⟩ := h i ((hdemand i x hi).mpr hx)
    exact ⟨p,(hhit p i x hi).mp hp⟩
  · intro h i hi
    obtain ⟨p,hp⟩ := h (D.base i) ((hdemand i _ (D.base_mem i)).mp hi)
    exact ⟨p,(hhit p i _ (D.base_mem i)).mpr hp⟩

omit [DecidableEq C] in
theorem missed_cell_witness (U : Set X) (demand : C → Bool)
    (hdemand : ∀ i x, x ∈ D.region i → (demand i = true ↔ x ∈ U))
    (piece : I → Set X) (hit : I → C → Bool)
    (hhit : ∀ p i x, x ∈ D.region i → (hit p i = true ↔ x ∈ piece p))
    {i : C} (hi : i ∈ missed demand hit) :
    (D.region i).Nonempty ∧ ∀ x ∈ D.region i, x ∈ U ∧ ∀ p, x ∉ piece p := by
  obtain ⟨_,hU,hm⟩ := Finset.mem_filter.mp hi
  refine ⟨D.nonempty i,fun x hx => ⟨(hdemand i x hx).mp hU,fun p hp => ?_⟩⟩
  have h := (hhit p i x hx).mpr hp
  rw [hm p] at h
  contradiction

end Topology
end CellFlags
end SmallCover
