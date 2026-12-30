import SmallCover.Draft.FanScan
import SmallCover.Draft.VegasSection
import SmallCover.Draft.OneVoxel

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

/-! A second implementation of the local queries. All cuts are
arrangement rows. No clipped mesh or separation oracle is used. -/
structure Table (J : Type) where
  row : J → Row
  fallback : J

variable {J : Type} [Fintype J]
namespace Table
variable (V : Table J)
def list {J : Type} [Fintype J] : List J := Finset.univ.toList
theorem allRows (j : J) : j ∈ (list : List J) := by simp [list]
abbrev samples := pts V.row list V.fallback
abbrev Node := ↥V.samples
abbrev D := atlas V.row
def point (i : V.Node) := pt i.val
def region (i : V.Node) := cell V.D (V.point i)
def signs (i : V.Node) := tag V.row i.val
def leFace (i j : V.Node) := below V.row list j.val i.val

theorem count : Fintype.card V.Node ≤ 4*(2*Fintype.card J+1)^3 := by
  simpa [Node,samples,list] using sample_count V.row list V.fallback
theorem own (i) : V.point i ∈ V.region i := here _ _
theorem entry {x : Space} {i : V.Node} :
    x ∈ V.region i ↔ key V.D x = V.signs i := by
  rw [region,inside,signs,tag_eq];rfl
theorem pick (x : Space) : ∃ i, x ∈ V.region i := by
  obtain ⟨_,⟨q,h,rfl⟩,e⟩ := (sample_correct V.row list V.fallback allRows).pick x
  exact ⟨⟨q,h⟩,inside.mpr e⟩

theorem face (i j) : V.leFace i j = true ↔ V.region i ⊆ closure (V.region j) := by
  rw [leFace,below_iff allRows]
  constructor
  · intro h x hx
    apply closer.mpr
    unfold down
    rw [inside.mp hx]
    exact h
  exact fun u => closer.mp (u (V.own i))

def system : CellSystem Space V.Node where
  region := V.region
  cover := V.pick
  nonempty i := ⟨_,V.own i⟩
  preconnected _ := affineCell_preconnected _ _ _
  frontier i j h := by
    obtain ⟨x,hx,xj⟩ := h
    intro y hy
    apply closer.mpr
    unfold down
    rw [(inside.mp hy).trans (inside.mp hx).symm]
    exact closer.mp xj

def Reads (m : V.Node → Bool) (U : Set Space) :=
  ∀ i x, x ∈ V.region i → (m i = true ↔ x ∈ U)

variable {V} {m : V.Node → Bool} {U : Set Space}
theorem Reads.cells (h : V.Reads m U) : Cellwise V.region U := by
  rintro i ⟨x,hx,u⟩ y hy
  exact (‹V.Reads m U› i y hy).mp ((‹V.Reads m U› i x hx).mpr u)
theorem Reads.openPart (h : V.Reads m U) :
    V.Reads (CellFlags.interior V.leFace m) (interior U) :=
  fun _ _ hx => CellFlags.interior_correct V.system V.leFace V.face U h.cells m h hx

def net (V : Table J) (m : V.Node → Bool) (i : V.Node) :=
  finiteReach (CellFlags.edge V.leFace m) i (Fintype.card V.Node)

theorem Reads.join (h : V.Reads m U) {i : V.Node} (p : m i = true) (j : V.Node) {x : Space}
    (hx : x ∈ V.region j) : j ∈ V.net m i ↔ x ∈ connectedComponentIn U (V.point i) := by
  rw [net,finiteReach_iff,mem_component_iff_cellChain V.region V.system.preconnected V.pick
    V.system.frontier U h.cells V.point V.own ⟨_,V.own i,(h i _ (V.own i)).mp p⟩ hx]
  exact ⟨Relation.EqvGen.mono fun _ _ => (CellFlags.edge_correct V.system V.leFace V.face U m h _ _).mp,
    Relation.EqvGen.mono fun _ _ => (CellFlags.edge_correct V.system V.leFace V.face U m h _ _).mpr⟩

def rim (V : Table J) (m : V.Node → Bool) (i : V.Node) (σ : J → AffineSign) :=
  decide (∃ j ∈ V.net m i, ∀ t, σ t = .zero ∨ σ t = V.signs j t)

theorem Reads.rim (h : V.Reads m U) {i : V.Node} (p : m i = true) :
    represents V.row (V.rim m i) (closure (connectedComponentIn U (V.point i))) := by
  intro x
  obtain ⟨j,hj⟩ := V.pick x
  have w : V.system.base i ∈ connectedComponentIn U (V.point i) :=
    (h.join p i (V.system.base_mem i)).mp (finiteReach_start _ _ _)
  rw [connectedComponentIn_eq w,← CellFlags.componentClosure_correct V.system V.leFace V.face U
    h.cells m h p hj,Table.rim,CellFlags.componentClosure,decide_eq_true_eq,decide_eq_true_eq,
    V.entry.mp hj]
  simp only [net,leFace,below,list,List.all_eq_true,decide_eq_true_eq,signs,Finset.mem_toList,
    Finset.mem_univ,true_implies]

end Table
end SmallCover.Draft.Panels

