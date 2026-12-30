import SmallCover.Draft.BarContact

/-! One boundary component for the entire construction. Start with a
single bar and repeatedly attach a new bar with one bridge. All choices
are legal and each step increases the count of bars by one. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {F V : Set Bar} {D : Set Addr} {a b : Bar} {s : Addr}

structure Tree (V : Set Bar) (D : Set Addr) : Prop where
  active : V.Nonempty
  fin : D.Finite
  count : D.ncard + 1 = V.ncard
  links : Attached V D
  good : regularJob (material (layout V D))
  rim : IsConnected (frontier (material (layout V D)))

theorem seed (va : a.bot < a.top) : Tree {a} ∅ := by
  have eq : material (layout {a} ∅) = box (rib a) := by simp [layout,one_face]
  refine ⟨singleton_nonempty _,finite_empty,by simp,by simp [Attached],?_,?_⟩
  · rw [eq]
    unfold rib
    exact Frame.bar_regular (by omega) (by omega)
  · rw [eq]
    simp only [rib,box]
    apply complete_rim <;> norm_cast <;> omega

theorem extend_tree (h : Split F) (sub : V ⊆ F) (g : Tree V D)
    (va : a ∈ V) (vf : b ∈ F) (away : b ∉ V) (e : spans a b s) :
    Tree (insert b V) (insert s D) := by
  have small := h.restrict sub
  have big := h.restrict (insert_subset vf sub)
  have eq : layout V D ∪ {rib b} ∪ {link s} = layout (insert b V) (insert s D) := by
    unfold layout
    rw [image_insert_eq,image_insert_eq,insert_eq,insert_eq]
    ac_rfl
  have data := layout_valid big.toValid (g.fin.insert s)
  rw [← eq] at data
  obtain ⟨fin,pos,sep⟩ := data
  have seam := no_seam fin pos sep
  have cl := (compact_material (layout_valid small.toValid g.fin).1).isClosed
  have rb : regularJob (box (rib b)) := by
    have := h.pos _ vf
    unfold rib
    exact Frame.bar_regular (by omega) (by omega)
  have rh : regularJob (box (link s)) := by
    unfold link
    exact Frame.bar_regular (by omega) (by omega)
  have inc : box (rib a) ⊆ material (layout V D) :=
    fun _ x => mem_iUnion₂.mpr ⟨rib a,.inl (mem_image_of_mem _ va),x⟩
  have glued := grow_branch (link_junction e) cl plate_closed plate_closed plate_closed inc
    (isolated_new h sub g.links vf away) (local_contact h sub g.links g.fin va vf away e)
    seam ⟨g.good,g.rim⟩ rb rh
  have mat : material (layout (insert b V) (insert s D)) =
      material (layout V D) ∪ box (rib b) ∪ box (link s) := by
    rw [← eq,material_union,material_union,one_face,one_face]
  refine ⟨⟨b,mem_insert _ _⟩,g.fin.insert _,?_,?_,mat.symm ▸ glued.1,mat.symm ▸ glued.2⟩
  · rw [ncard_insert_of_not_mem away small.fin,
      ncard_insert_of_not_mem (fresh_link h sub g.links vf away e) g.fin,g.count]
  · intro z hz
    rcases mem_insert_iff.mp hz with rfl|hz
    · exact ⟨a,mem_insert_of_mem _ va,b,mem_insert _ _,e⟩
    obtain ⟨u,hu,v,hv,w⟩ := g.links z hz
    exact ⟨u,mem_insert_of_mem _ hu,v,mem_insert_of_mem _ hv,w⟩

theorem finish_tree {V : Set Bar} {D : Set Addr} (h : Split F) (conn : IsConnected (unionOf F))
    (sub : V ⊆ F) (g : Tree V D) (n : ℕ) (left : F.ncard ≤ V.ncard + n) :
    ∃ E, Tree F E := by
  by_cases eq : V = F
  · subst V; exact ⟨D,g⟩
  have miss : (F \ V).Nonempty := by
    obtain ⟨x,hx,hv⟩ := (ssubset_iff_of_subset sub).mp (ssubset_of_subset_of_ne sub eq)
    exact ⟨x,hx,hv⟩
  obtain ⟨u,hu,w,hw,z,hit⟩ := choose_crossing h conn sub g.active miss
  have new := extend_tree h sub g hu hw.1 hw.2 hit
  have step := ncard_insert_of_not_mem hw.2 (h.fin.subset sub)
  cases n with
  | zero =>
    have := ncard_le_ncard (insert_subset hw.1 sub) h.fin
    omega
  | succ k => exact finish_tree h conn (insert_subset hw.1 sub) new k (by omega)
termination_by n

theorem spanning (h : Split F) (conn : IsConnected (unionOf F)) : ∃ D, Tree F D := by
  obtain ⟨q,hq⟩ := conn.1
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp hq
  exact finish_tree h conn (singleton_subset_iff.mpr ha) (seed (h.pos _ ha)) F.ncard (by omega)

end SmallCover.Draft.Mesh.Bars

