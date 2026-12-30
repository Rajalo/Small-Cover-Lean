import SmallCover.EpsilonNets
import SmallCover.Geometry

/-! Component closures are unions of cells in a finite cell decomposition.
This proves the topological bookkeeping behind the trace bound. The actual
hyperplane construction and polynomial count are proved in AffineCells.lean
and AffineSignCount.lean. -/
noncomputable section
open scoped Classical

namespace SmallCover

variable {X Cell : Type*} [TopologicalSpace X] [Fintype Cell]

def Cellwise (region : Cell → Set X) (A : Set X) : Prop :=
  ∀ i, (region i ∩ A).Nonempty → region i ⊆ A

omit [Fintype Cell] [TopologicalSpace X] in
theorem Cellwise.compl {region : Cell → Set X} {A : Set X}
    (hA : Cellwise region A) : Cellwise region Aᶜ := by
  intro i hi y hy hya
  obtain ⟨x, hxi, hxA⟩ := hi
  exact hxA (hA i ⟨y, hy, hya⟩ hxi)

omit [Fintype Cell] [TopologicalSpace X] in
theorem Cellwise.inter {region : Cell → Set X} {A B : Set X}
    (hA : Cellwise region A) (hB : Cellwise region B) : Cellwise region (A ∩ B) := by
  intro i hi y hy
  obtain ⟨x, hxi, hxA, hxB⟩ := hi
  exact ⟨hA i ⟨x, hxi, hxA⟩ hy, hB i ⟨x, hxi, hxB⟩ hy⟩

omit [Fintype Cell] [TopologicalSpace X] in
theorem Cellwise.refine {Other : Type*} {region : Cell → Set X}
    {finer : Other → Set X} {A : Set X} (hA : Cellwise region A)
    (hrefine : ∀ i, ∃ j, finer i ⊆ region j) : Cellwise finer A := by
  intro i hi
  obtain ⟨j, hij⟩ := hrefine i
  obtain ⟨x, hxi, hxA⟩ := hi
  exact hij.trans (hA j ⟨x, hij hxi, hxA⟩)

omit [Fintype Cell] in
theorem cellwise_component (region : Cell → Set X)
    (hconn : ∀ i, IsPreconnected (region i)) (A : Set X)
    (hA : Cellwise region A) (a : X) : Cellwise region (connectedComponentIn A a) := by
  intro i hi
  obtain ⟨x, hxi, hxa⟩ := hi
  have hxA : x ∈ A := connectedComponentIn_subset A a hxa
  have hsub : region i ⊆ A := hA i ⟨x, hxi, hxA⟩
  have hcomponent := (hconn i).subset_connectedComponentIn hxi hsub
  rw [← connectedComponentIn_eq hxa] at hcomponent
  exact hcomponent

theorem cellwise_closure (region : Cell → Set X)
    (hcover : ∀ x, ∃ i, x ∈ region i)
    (hfrontier : ∀ i, Cellwise region (closure (region i)))
    (A : Set X) (hA : Cellwise region A) : Cellwise region (closure A) := by
  let active : Finset Cell := Finset.univ.filter (fun i => (region i ∩ A).Nonempty)
  let F : Set X := ⋃ i ∈ active, closure (region i)
  have hF : IsClosed F := isClosed_biUnion_finset fun i _ => isClosed_closure
  have hsub : A ⊆ F := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    have hactive : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi, hx⟩
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hactive, subset_closure hi⟩⟩
  have hcl : closure A ⊆ F := closure_minimal hsub hF
  intro j hj
  obtain ⟨x, hxj, hxa⟩ := hj
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcl hxa)
  obtain ⟨hactive, hxclosure⟩ := Set.mem_iUnion.mp hi
  have hji : region j ⊆ closure (region i) := hfrontier i j ⟨x, hxj, hxclosure⟩
  have hia : region i ⊆ A := hA i (Finset.mem_filter.mp hactive).2
  exact hji.trans (closure_mono hia)

theorem cellwise_interior (region : Cell → Set X)
    (hcover : ∀ x, ∃ i, x ∈ region i)
    (hfrontier : ∀ i, Cellwise region (closure (region i)))
    (A : Set X) (hA : Cellwise region A) : Cellwise region (interior A) := by
  have h := (cellwise_closure region hcover hfrontier Aᶜ hA.compl).compl
  simpa only [closure_compl, compl_compl] using h

theorem cellwise_component_closure (region : Cell → Set X)
    (hconn : ∀ i, IsPreconnected (region i))
    (hcover : ∀ x, ∃ i, x ∈ region i)
    (hfrontier : ∀ i, Cellwise region (closure (region i)))
    (A : Set X) (hA : Cellwise region A) (a : X) :
    Cellwise region (closure (connectedComponentIn A a)) :=
  cellwise_closure region hcover hfrontier _ (cellwise_component region hconn A hA a)

end SmallCover

namespace SmallCover

variable {Point Candidate I Cell : Type*} [Fintype I]
  [DecidableEq I] [Fintype Cell]

/-- Count all traces on the continuous demand set, rather than only the traces
of a prespecified finite witness subset. -/
theorem traceFamily_card_le_of_labels (hit : Candidate → Point → Prop)
    (demand : Set Point) (sample : I → Candidate) (label : Point → Cell)
    (hconstant : ∀ x ∈ demand, ∀ y ∈ demand, label x = label y →
      sampleTrace hit sample x = sampleTrace hit sample y) :
    (traceFamily hit demand sample).card ≤ Fintype.card Cell := by
  let g : Cell → Finset I := fun z =>
    if h : ∃ x ∈ demand, label x = z then sampleTrace hit sample (Classical.choose h) else ∅
  have hg (x : Point) (hx : x ∈ demand) : g (label x) = sampleTrace hit sample x := by
    have he : ∃ y ∈ demand, label y = label x := ⟨x, hx, rfl⟩
    simp only [g, dif_pos he]
    exact hconstant _ (Classical.choose_spec he).1 x hx (Classical.choose_spec he).2
  have hsub : traceFamily hit demand sample ⊆ Finset.univ.image g := by
    intro T hT
    obtain ⟨_, x, hx, he⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_image.mpr ⟨label x, Finset.mem_univ _, (hg x hx).trans he⟩
  exact (Finset.card_le_card hsub).trans
    (by simpa using Finset.card_image_le (s := Finset.univ) (f := g))

theorem component_closure_trace_bound [TopologicalSpace Point]
    (region : Cell → Set Point) (hconn : ∀ i, IsPreconnected (region i))
    (hcover : ∀ x, ∃ i, x ∈ region i)
    (hfrontier : ∀ i, Cellwise region (closure (region i)))
    (ambient : Candidate → Set Point) (base : Candidate → Point)
    (demand : Set Point) (sample : I → Candidate)
    (hambient : ∀ i, Cellwise region (ambient (sample i))) :
    (traceFamily (fun f x => x ∈ closure (connectedComponentIn (ambient f) (base f)))
      demand sample).card ≤ Fintype.card Cell := by
  let label : Point → Cell := fun x => Classical.choose (hcover x)
  have hlabel (x : Point) : x ∈ region (label x) := Classical.choose_spec (hcover x)
  apply traceFamily_card_le_of_labels _ demand sample label
  intro x hx y hy he
  apply Finset.ext
  intro i
  simp only [sampleTrace, Finset.mem_filter, Finset.mem_univ, true_and]
  have hpiece := cellwise_component_closure region hconn hcover hfrontier
    (ambient (sample i)) (hambient i) (base (sample i))
  have hycell : y ∈ region (label x) := by rw [he]; exact hlabel y
  constructor
  · intro h
    exact hpiece (label x) ⟨x, hlabel x, h⟩ hycell
  · intro h
    exact hpiece (label x) ⟨y, hycell, h⟩ (hlabel x)

end SmallCover
