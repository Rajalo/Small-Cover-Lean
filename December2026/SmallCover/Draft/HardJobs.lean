import SmallCover.Draft.SimpleSize

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

/-! The four meanings of feasibility. Material is allowed arbitrary
real vertices and arbitrary overlaps in a cover. An unused slot in a
rectangular allocation will be removed before invoking a solver. -/

inductive Poly : Set Plane → Prop
  | rect {U : Set Plane} : Parts U → Poly U
  | hull (t : Finset Plane) : Poly (convexHull ℝ (t : Set Plane))
  | union {U V : Set Plane} : Poly U → Poly V → Poly (U ∪ V)

def piece (P : Set Plane) := regularJob P ∧ Poly P

inductive group : Set Plane → Prop
  | empty : group ∅
  | one {U : Set Plane} : piece U → group U
  | union {U V : Set Plane} : group U → group V → group (U ∪ V)

theorem grouped (h : Parts P) : group P := by
  induction h with
  | empty => exact .empty
  | @basic l r b t x y =>
    have pr : Parts (Icc l r ×ˢ Icc b t) := .basic x y
    refine .one ⟨⟨?_,pr.regular⟩,.rect pr⟩
    rw [interior_prod_eq,interior_Icc,interior_Icc]
    exact (isConnected_Ioo x).prod (isConnected_Ioo y)
  | union _ _ a b => exact .union a b

inductive Mode where
  | connected | disco
  deriving DecidableEq, Repr
inductive Task where
  | cover | partition
  deriving DecidableEq, Repr

def domainFor : Mode → Set Plane → Prop
  | .connected => polygon
  | .disco => simple

def allowedJob : Mode → Set Plane → Prop
  | .connected => piece
  | .disco => fun U => U.Nonempty ∧ group U

def plan (s : Mode) (t : Task) (P : Set Plane) (k : ℕ) :=
  ∃ f : Fin k → Set Plane, (⋃ i, f i) = P ∧
    (∀ i, allowedJob s (f i) ∧ ∃ u, f i ⊆ printBox 1 u) ∧
    (t = .partition → ∀ i j, i ≠ j → Disjoint (interior (f i)) (interior (f j)))

def yes (s : Mode) (t : Task) (P : Set Plane) (K : ℕ) := ∃ k ≤ K, plan s t P k

theorem relaxed {s : Mode} {t : Task} (h : plan s t P k) : HasBoxes 1 P k := by
  obtain ⟨f,rfl,g,_⟩ := h
  choose u hu using fun i => (g i).2
  refine ⟨u,?_⟩
  intro z hz
  obtain ⟨i,w⟩ := mem_iUnion.mp hz
  exact ⟨i,box_sq.mp (hu i w)⟩

theorem promote (h : unitCover P k) : plan .connected .cover P k := by
  obtain ⟨f,h,a⟩ := h
  refine ⟨f,h,fun i => ?_,by simp⟩
  obtain ⟨g,u,fit⟩ := a i
  exact ⟨⟨g.2.1,.rect g.parts⟩,u,fun z hz => box_sq.mpr (fit z hz)⟩

/-- Aamand et al., Theorem 10, used only on the connected partition
branch. The at-most formulation follows from equality of the optima. -/
def CoverToPartition :=
  ∀ (P : Set Plane), polygon P → ∀ k, plan .connected .cover P k →
    yes .connected .partition P k

theorem drop_empty (t : Task) (h : discoPartition 1 P k) : yes .disco t P k := by
  obtain ⟨f,eq,g,dis⟩ := h
  let live := Finset.univ.filter (fun i => (f i).Nonempty)
  let e := live.equivFin.symm
  have le : live.card ≤ k := (Finset.card_filter_le _ _).trans (by simp)
  refine ⟨_,le,fun i => f (e i),?_,?_,?_⟩
  · rw [← eq]
    ext z
    simp only [mem_iUnion]
    refine ⟨fun ⟨i,h⟩ => ⟨_,h⟩,?_⟩
    rintro ⟨i,h⟩
    let j : ↥live := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,z,h⟩⟩
    exact ⟨e.symm j,by rw [e.apply_symm_apply]; exact h⟩
  · intro i
    exact ⟨⟨(Finset.mem_filter.mp (e i).property).2,grouped (g (e i)).1⟩,(g (e i)).2⟩
  intro _ i j ne
  exact dis _ _ (fun eq => ne (e.injective (Subtype.ext eq)))

theorem weakening {s : Mode} {t : Task} (a : k ≤ m) (h : yes s t P k) : yes s t P m := by
  obtain ⟨i,b,g⟩ := h
  exact ⟨i,b.trans a,g⟩

/-- Only the connected partition case invokes the prior theorem. -/
def needsPrior (s : Mode) (t : Task) :=
  s = .connected → t = .partition → CoverToPartition

theorem route (t : Task) (p : needsPrior .connected t) (g : polygon P)
    (h : unitCover P k) : yes .connected t P k := by
  cases t with
  | cover => exact ⟨_,le_rfl,promote h⟩
  | partition => exact p rfl rfl P g k (promote h)

end SmallCover.Draft.Mesh.Hardness
