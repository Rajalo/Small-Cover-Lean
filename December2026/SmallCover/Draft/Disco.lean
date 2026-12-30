import SmallCover.Draft.Rectangles

/-! For a finite rectangular region and any positive side length, a
box cover gives a partition into disconnected jobs. Give each open
part to the first available box and close it afterwards. The proof
does not discard points on a square or a column boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

variable {D : ℝ} {P U : Set Plane} {K : ℕ} {u : Fin K → Plane}

def printBox (d : ℝ) (p : Plane) : Set Plane := Icc p.1 (p.1+d) ×ˢ Icc p.2 (p.2+d)
def free (U : Set Plane) (d : ℝ) (u : Fin K → Plane) (i : Fin K) :=
  U \ (⋃ j ∈ Iio i, printBox d (u j))
def allocated (U : Set Plane) (d : ℝ) (u : Fin K → Plane) (i : Fin K) :=
  closure (free U d u i ∩ interior (printBox d (u i)))

def discoCover (d : ℝ) (P : Set Plane) (K : ℕ) :=
  ∃ f : Fin K → Set Plane, (⋃ i, f i) = P ∧ ∀ i, Parts (f i) ∧ ∃ p, f i ⊆ printBox d p

def discoPartition (d : ℝ) (P : Set Plane) (K : ℕ) :=
  ∃ f : Fin K → Set Plane, (⋃ i, f i) = P ∧
    (∀ i, Parts (f i) ∧ ∃ p, f i ⊆ printBox d p) ∧
    ∀ i j, i ≠ j → Disjoint (interior (f i)) (interior (f j))

theorem box_sq {p w : Plane} : w ∈ printBox D p ↔ Sq D p w :=
  ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem free_open (h : OpenRects U) (d : ℝ) (u : Fin K → Plane) (i : Fin K) :
    OpenRects (free U d u i) :=
  OpenRects.remove (toFinite (Iio i)) (f:=fun j => printBox d (u j))
    (fun _ => ⟨_,_,_,_,rfl⟩) h

theorem allocated_parts (h : OpenRects U) (d : ℝ) (u : Fin K → Plane) (i : Fin K) :
    Parts (allocated U d u i) := by
  unfold allocated printBox
  rw [interior_prod_eq,interior_Icc,interior_Icc]
  exact ((free_open h d u i).restrict _ _ _ _).parts

theorem allocated_fit (U : Set Plane) (d : ℝ) (u : Fin K → Plane) (i : Fin K) :
    allocated U d u i ⊆ printBox d (u i) :=
  closure_minimal (fun _ h => interior_subset h.2) (isClosed_Icc.prod isClosed_Icc)

theorem earlier_disjoint (U : Set Plane) (d : ℝ) (u : Fin K → Plane) {i j : Fin K} (h : i < j) :
    Disjoint (interior (allocated U d u i)) (interior (allocated U d u j)) := by
  have g : allocated U d u j ⊆ (interior (printBox d (u i)))ᶜ := by
    rw [← closure_compl]
    apply closure_mono
    exact fun _ z w => z.1.2 (mem_iUnion₂.mpr ⟨i,h,w⟩)
  exact disjoint_left.mpr fun _ hi hj =>
    g (interior_subset hj) (interior_mono (allocated_fit U d u i) hi)

theorem allocation_exact (hd : 0 < D) (h : OpenRects U)
    (cover : ∀ z ∈ U, ∃ i, Sq D (u i) z) :
    (⋃ i, allocated U D u i) = closure U := by
  apply Subset.antisymm
  · apply iUnion_subset
    exact fun i => closure_mono fun _ hp => hp.1.1
  apply closure_minimal _ (isClosed_iUnion_of_finite fun i => isClosed_closure)
  intro z hz
  let candidates := Finset.univ.filter (fun i => z ∈ printBox D (u i))
  have ne : candidates.Nonempty := by
    obtain ⟨i,hi⟩ := cover z hz
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,box_sq.mpr hi⟩⟩
  let i := candidates.min' ne
  have hi : z ∈ printBox D (u i) := (Finset.mem_filter.mp (candidates.min'_mem ne)).2
  have untouched : z ∈ free U D u i := by
    refine ⟨hz,?_⟩
    intro g
    obtain ⟨j,hj,hit⟩ := mem_iUnion₂.mp g
    exact (not_le_of_gt (show j < i from hj))
      (candidates.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hit⟩))
  have reg : closure (interior (printBox D (u i))) = printBox D (u i) :=
    (show Parts (printBox D (u i)) from .basic (lt_add_of_pos_right _ hd)
      (lt_add_of_pos_right _ hd)).regular
  exact mem_iUnion.mpr ⟨i,(free_open h D u i).opened.inter_closure ⟨untouched,reg.symm ▸ hi⟩⟩

theorem allocate_boxes (hd : 0 < D) (p : Parts P) (c : HasBoxes D P K) :
    discoPartition D P K := by
  obtain ⟨U,g,rfl⟩ := p.witness
  obtain ⟨u,h⟩ := c
  refine ⟨allocated U D u,allocation_exact hd g (fun z hz => h z (subset_closure hz)),
    fun i => ⟨allocated_parts g D u i,_,allocated_fit U D u i⟩,?_⟩
  intro i j ne
  rcases lt_or_gt_of_ne ne with a|a
  · exact earlier_disjoint U D u a
  · exact (earlier_disjoint U D u a).symm

theorem discoPartition.cover (h : discoPartition D P K) : discoCover D P K := by
  obtain ⟨f,e,h,_⟩ := h
  exact ⟨f,e,h⟩

theorem discoCover.boxes (h : discoCover D P K) : HasBoxes D P K := by
  obtain ⟨f,rfl,g⟩ := h
  choose u hu using fun i => (g i).2
  refine ⟨u,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := mem_iUnion.mp hz
  exact ⟨i,box_sq.mp (hu i hi)⟩

theorem disco_equivalence (hd : 0 < D) (p : Parts P) (K : ℕ) :
    (discoPartition D P K ↔ HasBoxes D P K) ∧ (discoCover D P K ↔ HasBoxes D P K) :=
  ⟨⟨fun h => h.cover.boxes,allocate_boxes hd p⟩,⟨discoCover.boxes,fun h => (allocate_boxes hd p h).cover⟩⟩

end SmallCover.Draft.Mesh
