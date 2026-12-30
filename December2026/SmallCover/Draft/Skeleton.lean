import SmallCover.Draft.Jobs

/-! Finite mesh subcomplexes with a full skeleton. Each face connects
to its southwest corner, the vertical through that corner, and finally
the bottom edge. The argument allows degenerate ambient rectangles. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
def valid (e : Rect) := e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2
def withinBox (e f : Rect) := f.1.1 ≤ e.1.1 ∧ e.2.1 ≤ f.2.1 ∧
  f.1.2 ≤ e.1.2 ∧ e.2.2 ≤ f.2.2
def skeleton (e : Rect) (Z : Set Addr) :=
  {f | valid f ∧ withinBox f e ∧
    (f.1.1 = f.2.1 ∨ f.1.2 = f.2.2 ∨ ∃ z ∈ Z, withinBox f (tile z))}

variable {e f g : Rect} {Z : Set Addr}

theorem within_trans (h : withinBox e f) (k : withinBox f g) : withinBox e g := by
  unfold withinBox at *
  omega

theorem within_subset (h : withinBox f e) : box f ⊆ box e := by
  intro p hp
  exact ⟨Icc_subset_Icc (Int.cast_le.mpr h.1) (Int.cast_le.mpr h.2.1) hp.1,
    Icc_subset_Icc (Int.cast_le.mpr h.2.2.1) (Int.cast_le.mpr h.2.2.2) hp.2⟩

theorem skeleton_finite (e : Rect) (Z : Set Addr) : (skeleton e Z).Finite := by
  let A := (finite_Icc e.1.1 e.2.1).prod (finite_Icc e.1.2 e.2.2)
  apply (A.prod A).subset
  intro f h
  obtain ⟨v,g,_⟩ := h
  unfold valid at v
  unfold withinBox at g
  simp only [mem_prod,mem_Icc]
  omega

theorem skeleton_ordered (e : Rect) (Z : Set Addr) : ordered (skeleton e Z) :=
  fun _ h => h.1

theorem skeleton_mono (h : withinBox f e) : skeleton f Z ⊆ skeleton e Z :=
  fun _ g => ⟨g.1,within_trans g.2.1 h,g.2.2⟩

theorem skeleton_bound (e : Rect) (Z : Set Addr) : material (skeleton e Z) ⊆ box e := by
  intro p hp
  obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp hp
  exact within_subset hf.2.1 hp

theorem skeleton_tile {z : Addr} (h : z ∈ Z) (g : withinBox (tile z) e) :
    box (tile z) ⊆ material (skeleton e Z) := by
  intro p hp
  refine mem_iUnion₂.mpr ⟨tile z,⟨?_,g,.inr (.inr ⟨z,h,?_⟩)⟩,hp⟩
  · simp [valid,tile]
  · simp [withinBox]

theorem box_connected (h : valid e) : IsConnected (box e) :=
  (isConnected_Icc (Int.cast_le.mpr h.1)).prod (isConnected_Icc (Int.cast_le.mpr h.2))

theorem corner_mem (h : valid e) : realPt e.1 ∈ box e :=
  ⟨⟨le_rfl,Int.cast_le.mpr h.1⟩,⟨le_rfl,Int.cast_le.mpr h.2⟩⟩

theorem skeleton_connected (h : valid e) (Z : Set Addr) :
    IsConnected (material (skeleton e Z)) := by
  let bottom : Rect := (e.1,(e.2.1,e.1.2))
  have bot : bottom ∈ skeleton e Z := by
    unfold valid at h
    exact ⟨⟨h.1,le_rfl⟩,⟨le_rfl,le_rfl,le_rfl,h.2⟩,.inr (.inl rfl)⟩
  have sub (f) (hf : f ∈ skeleton e Z) : box f ⊆ material (skeleton e Z) :=
    fun _ hp => mem_iUnion₂.mpr ⟨f,hf,hp⟩
  have a : realPt e.1 ∈ box bottom := corner_mem bot.1
  refine ⟨⟨_,sub bottom bot a⟩,isPreconnected_of_forall (realPt e.1) ?_⟩
  intro p hp
  obtain ⟨f,hf,g⟩ := mem_iUnion₂.mp hp
  let spine : Rect := ((f.1.1,e.1.2),(f.1.1,e.2.2))
  have m := hf.1
  have w := hf.2.1
  have x : f.1.1 ≤ e.2.1 := m.1.trans w.2.1
  have y : f.1.2 ≤ e.2.2 := m.2.trans w.2.2.2
  have v : spine ∈ skeleton e Z :=
    ⟨⟨le_rfl,h.2⟩,⟨w.1,x,le_rfl,le_rfl⟩,.inl rfl⟩
  have meet : realPt spine.1 ∈ box bottom :=
    ⟨⟨Int.cast_le.mpr w.1,Int.cast_le.mpr x⟩,⟨le_rfl,le_rfl⟩⟩
  have up : realPt f.1 ∈ box spine :=
    ⟨⟨le_rfl,le_rfl⟩,⟨Int.cast_le.mpr w.2.2.1,Int.cast_le.mpr y⟩⟩
  have conn := (box_connected bot.1).union ⟨_,meet,corner_mem v.1⟩ (box_connected v.1)
  exact ⟨box bottom ∪ box spine ∪ box f,union_subset (union_subset (sub _ bot) (sub _ v)) (sub _ hf),
    .inl (.inl a),.inr g,(conn.union ⟨_,.inr up,corner_mem m⟩ (box_connected m)).2⟩
end SmallCover.Draft.Mesh
