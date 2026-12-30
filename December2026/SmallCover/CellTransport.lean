import SmallCover.CellIncidence

/-! Transport of interiors, closures, connected components, and exact covers
between finite cell decompositions with the same closure incidence relation. -/
noncomputable section
open scoped Classical

namespace SmallCover

structure CellSystem (X Cell : Type*) [TopologicalSpace X] where
  region : Cell → Set X
  nonempty : ∀ i, (region i).Nonempty
  preconnected : ∀ i, IsPreconnected (region i)
  cover : ∀ x, ∃ i, x ∈ region i
  frontier : ∀ i, Cellwise region (closure (region i))

namespace CellSystem
variable {X Y Cell : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def base (D : CellSystem X Cell) (i : Cell) : X := Classical.choose (D.nonempty i)

theorem base_mem (D : CellSystem X Cell) (i : Cell) : D.base i ∈ D.region i :=
  Classical.choose_spec (D.nonempty i)

def SameIncidence (D : CellSystem X Cell) (E : CellSystem Y Cell) : Prop :=
  ∀ i j, (D.region i ⊆ closure (D.region j)) ↔ (E.region i ⊆ closure (E.region j))

def MatchedSets (D : CellSystem X Cell) (E : CellSystem Y Cell) (A : Set X) (B : Set Y) : Prop :=
  ∀ i, ∀ x ∈ D.region i, ∀ y ∈ E.region i, x ∈ A ↔ y ∈ B

theorem SameIncidence.symm {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (h : D.SameIncidence E) : E.SameIncidence D := fun i j => (h i j).symm

theorem MatchedSets.symm {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A : Set X} {B : Set Y} (h : MatchedSets D E A B) : MatchedSets E D B A :=
  fun i y hy x hx => (h i x hx y hy).symm

theorem MatchedSets.cellwise_left {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A : Set X} {B : Set Y} (h : MatchedSets D E A B) : Cellwise D.region A := by
  intro i hi x hx
  obtain ⟨z, hzi, hzA⟩ := hi
  exact (h i x hx (E.base i) (E.base_mem i)).mpr
    ((h i z hzi (E.base i) (E.base_mem i)).mp hzA)

theorem MatchedSets.cellwise_right {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A : Set X} {B : Set Y} (h : MatchedSets D E A B) : Cellwise E.region B :=
  h.symm.cellwise_left

theorem MatchedSets.active_iff {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A : Set X} {B : Set Y} (h : MatchedSets D E A B) (i : Cell) :
    CellActive D.region A i ↔ CellActive E.region B i := by
  constructor
  · rintro ⟨x, hx, hxA⟩
    exact ⟨E.base i, E.base_mem i, (h i x hx _ (E.base_mem i)).mp hxA⟩
  · rintro ⟨y, hy, hyB⟩
    exact ⟨D.base i, D.base_mem i, (h i _ (D.base_mem i) y hy).mpr hyB⟩

theorem MatchedSets.compl {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A : Set X} {B : Set Y} (h : MatchedSets D E A B) : MatchedSets D E Aᶜ Bᶜ :=
  fun i x hx y hy => not_congr (h i x hx y hy)

theorem MatchedSets.inter {D : CellSystem X Cell} {E : CellSystem Y Cell}
    {A A' : Set X} {B B' : Set Y} (h : MatchedSets D E A B) (h' : MatchedSets D E A' B') :
    MatchedSets D E (A ∩ A') (B ∩ B') :=
  fun i x hx y hy => and_congr (h i x hx y hy) (h' i x hx y hy)

theorem MatchedSets.chain_iff {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (hinc : D.SameIncidence E) {A : Set X} {B : Set Y} (h : MatchedSets D E A B)
    (i j : Cell) : CellChain D.region A i j ↔ CellChain E.region B i j := by
  have step (i j : Cell) : CellStep D.region A i j ↔ CellStep E.region B i j :=
    and_congr (h.active_iff i) (and_congr (h.active_iff j) (hinc i j))
  exact ⟨Relation.EqvGen.mono (fun i j => (step i j).mp),
    Relation.EqvGen.mono (fun i j => (step i j).mpr)⟩

variable [Fintype Cell]

/-- Closure membership in a cellwise set is a finite incidence test. -/
theorem mem_closure_cellwise (D : CellSystem X Cell) (A : Set X) (hA : Cellwise D.region A)
    {i : Cell} {x : X} (hx : x ∈ D.region i) :
    x ∈ closure A ↔ ∃ j, CellActive D.region A j ∧ D.region i ⊆ closure (D.region j) := by
  have he : A = ⋃ j ∈ (Finset.univ.filter (CellActive D.region A)), D.region j := by
    ext y
    constructor
    · intro hy
      obtain ⟨j, hj⟩ := D.cover y
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, y, hj, hy⟩, hj⟩⟩
    · intro hy
      obtain ⟨j, hy⟩ := Set.mem_iUnion.mp hy
      obtain ⟨hj, hyj⟩ := Set.mem_iUnion.mp hy
      exact hA j (Finset.mem_filter.mp hj).2 hyj
  have hcl : closure A = closedCellUnion D.region (CellActive D.region A) := by
    conv_lhs => rw [he, Finset.closure_biUnion]
    rfl
  rw [hcl, mem_closedCellUnion]
  constructor
  · rintro ⟨j, hj, hxj⟩
    exact ⟨j, hj, D.frontier j i ⟨x, hx, hxj⟩⟩
  · rintro ⟨j, hj, hij⟩
    exact ⟨j, hj, hij hx⟩

theorem MatchedSets.closure {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (hinc : D.SameIncidence E) {A : Set X} {B : Set Y} (h : MatchedSets D E A B) :
    MatchedSets D E (closure A) (closure B) := by
  intro i x hx y hy
  rw [D.mem_closure_cellwise A h.cellwise_left hx, E.mem_closure_cellwise B h.cellwise_right hy]
  exact exists_congr fun j => and_congr (h.active_iff j) (hinc i j)

theorem MatchedSets.interior {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (hinc : D.SameIncidence E) {A : Set X} {B : Set Y} (h : MatchedSets D E A B) :
    MatchedSets D E (interior A) (interior B) := by
  have hc := (h.compl.closure hinc).compl
  simpa only [closure_compl, compl_compl] using hc

/-- Components transfer by incidence chains, including the empty component
at a base outside the ambient set. -/
theorem MatchedSets.component {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (hinc : D.SameIncidence E) {A : Set X} {B : Set Y} (h : MatchedSets D E A B) (i : Cell) :
    MatchedSets D E (connectedComponentIn A (D.base i)) (connectedComponentIn B (E.base i)) := by
  by_cases hi : CellActive D.region A i
  · have hi' := (h.active_iff i).mp hi
    intro j x hx y hy
    rw [mem_component_iff_cellChain D.region D.preconnected D.cover D.frontier A
      h.cellwise_left D.base D.base_mem hi hx,
      mem_component_iff_cellChain E.region E.preconnected E.cover E.frontier B
      h.cellwise_right E.base E.base_mem hi' hy]
    exact h.chain_iff hinc i j
  · have ha : D.base i ∉ A := fun ha => hi ⟨D.base i, D.base_mem i, ha⟩
    have hb : E.base i ∉ B := fun hb => hi ((h.active_iff i).mpr ⟨E.base i, E.base_mem i, hb⟩)
    rw [connectedComponentIn_eq_empty ha, connectedComponentIn_eq_empty hb]
    exact fun _ _ _ _ _ => Iff.rfl

theorem MatchedSets.component_closure {D : CellSystem X Cell} {E : CellSystem Y Cell}
    (hinc : D.SameIncidence E) {A : Set X} {B : Set Y} (h : MatchedSets D E A B) (i : Cell) :
    MatchedSets D E (_root_.closure (connectedComponentIn A (D.base i)))
      (_root_.closure (connectedComponentIn B (E.base i))) := (h.component hinc i).closure hinc

omit [Fintype Cell] in
/-- Pointwise exact coverage is preserved; neither demand universe is finite. -/
theorem matched_covers_iff {Candidate : Type*} (D : CellSystem X Cell) (E : CellSystem Y Cell)
    (demand : Set X) (demand' : Set Y) (hU : MatchedSets D E demand demand')
    (pieces : Candidate → Set X) (pieces' : Candidate → Set Y)
    (hpieces : ∀ c, MatchedSets D E (pieces c) (pieces' c)) (S : Finset Candidate) :
    Covers (fun c x => x ∈ pieces c) demand S ↔ Covers (fun c y => y ∈ pieces' c) demand' S := by
  constructor
  · intro h y hy
    obtain ⟨i, hi⟩ := E.cover y
    have hx : D.base i ∈ demand := (hU i _ (D.base_mem i) y hi).mpr hy
    obtain ⟨c, hc, hxc⟩ := h _ hx
    exact ⟨c, hc, (hpieces c i _ (D.base_mem i) y hi).mp hxc⟩
  · intro h x hx
    obtain ⟨i, hi⟩ := D.cover x
    have hy : E.base i ∈ demand' := (hU i x hi _ (E.base_mem i)).mp hx
    obtain ⟨c, hc, hyc⟩ := h _ hy
    exact ⟨c, hc, (hpieces c i x hi _ (E.base_mem i)).mpr hyc⟩

end CellSystem
end SmallCover
