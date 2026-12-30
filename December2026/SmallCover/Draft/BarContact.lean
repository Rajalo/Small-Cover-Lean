import SmallCover.Draft.BarLayout

/-! Choosing a bridge across any nontrivial cut in the bar graph.
Opposite vertical levels are distinct, so every contact of two full
columns contains at least one complete row. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {F V : Set Bar} {a b : Bar} {p : Plane}

theorem Split.restrict (h : Split F) (sub : V ⊆ F) : Split V :=
  ⟨⟨h.fin.subset sub,fun _ ha => h.pos _ (sub ha),
    fun _ ha _ hb => h.sep _ (sub ha) _ (sub hb)⟩,
    fun _ ha _ hb => h.gap _ (sub ha) _ (sub hb)⟩

theorem choose_link (h : Split F) (va : a ∈ F) (vb : b ∈ F) (ne : a ≠ b)
    (x : p ∈ full a) (y : p ∈ full b) : spans a b (max a.col b.col,max a.bot b.bot) := by
  have l : a.col ≤ b.col + 1 := by exact_mod_cast x.1.1.trans y.1.2
  have r : b.col ≤ a.col + 1 := by exact_mod_cast y.1.1.trans x.1.2
  have g : overlap a b :=
    ⟨Int.cast_le.mp (x.2.1.trans y.2.2),Int.cast_le.mp (y.2.1.trans x.2.2)⟩
  have dif : a.col ≠ b.col := fun s => ne (h.gap _ va _ vb s g)
  have := h.pos _ va
  have := h.pos _ vb
  have := h.sep _ va _ vb
  have := h.sep _ vb _ va
  simp only [spans,socket]
  unfold overlap at g
  omega

theorem union_closed (fin : F.Finite) : IsClosed (unionOf F) :=
  fin.isClosed_biUnion fun _ _ => plate_closed

theorem choose_crossing (h : Split F) (conn : IsConnected (unionOf F))
    (sub : V ⊆ F) (some : V.Nonempty) (miss : (F \ V).Nonempty) :
    ∃ a ∈ V, ∃ b ∈ F \ V, ∃ s, spans a b s := by
  have cut : unionOf F ⊆ unionOf V ∪ unionOf (F \ V) := by
    intro q hq
    obtain ⟨t,vt,g⟩ := mem_iUnion₂.mp hq
    by_cases u : t ∈ V
    · exact .inl (mem_iUnion₂.mpr ⟨_,u,g⟩)
    · exact .inr (mem_iUnion₂.mpr ⟨t,⟨vt,u⟩,g⟩)
  have present (U : Set Bar) (inc : U ⊆ F) (ne : U.Nonempty) :
      (unionOf F ∩ unionOf U).Nonempty := by
    obtain ⟨z,v⟩ := ne
    let u : Plane := (z.col,z.bot)
    have inside : u ∈ full z :=
      ⟨⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩,le_rfl,Int.cast_le.mpr (h.pos _ (inc v)).le⟩
    exact ⟨u,mem_iUnion₂.mpr ⟨z,inc v,inside⟩,mem_iUnion₂.mpr ⟨z,v,inside⟩⟩
  obtain ⟨q,_,l,r⟩ := isPreconnected_closed_iff.mp conn.2 _ _ (union_closed (h.fin.subset sub))
    (union_closed h.fin.diff) cut (present V sub some) (present (F \ V) (fun _ hv => hv.1) miss)
  obtain ⟨i,x,u⟩ := mem_iUnion₂.mp l
  obtain ⟨j,y,v⟩ := mem_iUnion₂.mp r
  exact ⟨i,x,j,y,_,choose_link h (sub x) y.1 (fun eq => y.2 (eq ▸ x)) u v⟩

def Attached (V : Set Bar) (D : Set Addr) :=
  ∀ s ∈ D, ∃ a ∈ V, ∃ b ∈ V, spans a b s

variable {D : Set Addr} {s : Addr}

theorem isolated_new (h : Split F) (sub : V ⊆ F) (ok : Attached V D)
    (vf : b ∈ F) (away : b ∉ V) : Disjoint (material (layout V D)) (box (rib b)) := by
  apply disjoint_left.mpr
  intro q x y
  obtain ⟨e,g,w⟩ := mem_iUnion₂.mp x
  rcases g with ⟨i,v,rfl⟩|⟨t,v,rfl⟩
  · exact disjoint_left.mp (rib_separate h (sub v) vf (fun e => away (e ▸ v))) w y
  obtain ⟨i,vi,j,vj,hit⟩ := ok t v
  rcases only_pair h (sub vi) (sub vj) vf hit (contact_socket y w) with rfl|rfl <;> contradiction

theorem fresh_link (h : Split F) (sub : V ⊆ F) (ok : Attached V D)
    (vf : b ∈ F) (away : b ∉ V) (e : spans a b s) : s ∉ D := by
  intro d
  obtain ⟨i,vi,j,vj,hit⟩ := ok s d
  rcases only_pair h (sub vi) (sub vj) vf hit e.2.1 with rfl|rfl <;> contradiction

theorem local_contact (h : Split F) (sub : V ⊆ F) (ok : Attached V D) (fin : D.Finite)
    (va : a ∈ V) (vf : b ∈ F) (away : b ∉ V) (e : spans a b s) :
    ∀ p ∈ box (link s), p ∈ interior (material (layout V D)) ↔ p ∈ interior (box (rib a)) := by
  intro q y
  constructor
  · intro x
    obtain ⟨f,g,t⟩ := layout_valid (h.restrict sub).toValid fin
    obtain ⟨m,u,w⟩ := inner_member f g t x
    rcases u with ⟨i,v,rfl⟩|⟨z,v,rfl⟩
    · rcases only_pair h (sub va) vf (sub v) e (contact_socket (interior_subset w) y) with rfl|rfl
      · exact w
      · contradiction
    · have ne : z ≠ s := fun eq => fresh_link h sub ok vf away e (eq ▸ v)
      exact False.elim (disjoint_left.mp (link_separate ne) (interior_subset w) y)
  · apply interior_mono
    intro x g
    exact mem_iUnion₂.mpr ⟨rib a,.inl (mem_image_of_mem _ va),g⟩

end SmallCover.Draft.Mesh.Bars

