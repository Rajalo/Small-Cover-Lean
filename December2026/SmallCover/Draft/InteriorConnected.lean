import SmallCover.Draft.InteriorSector

/-! A regular closed orthogonal region with a connected frontier has
connected interior. In any putative separation, the closures of both
sides meet the frontier. A connected interior sector prevents them
meeting there at the same boundary point. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {P U V T : Set Plane} {p : Plane}

theorem touch_rim (cu : IsClosed U) (cv : IsClosed V)
    (cover : interior P ⊆ U ∪ V) (l : (interior P ∩ U).Nonempty)
    (r : (interior P ∩ V).Nonempty) (sep : ¬(interior P ∩ (U ∩ V)).Nonempty) :
    (frontier P ∩ closure (interior P ∩ U)).Nonempty := by
  have ne : interior P ∩ U ≠ univ := by
    obtain ⟨q,w,v⟩ := r
    intro bad
    have z : q ∈ interior P ∩ U := bad.symm ▸ mem_univ q
    exact sep ⟨q,w,z.2,v⟩
  obtain ⟨q,hq⟩ := nonempty_frontier_iff.mpr ⟨l,ne⟩
  have sub : (interior P ∩ U) ⊆ P := inter_subset_left.trans interior_subset
  refine ⟨q,⟨closure_mono sub hq.1,?_⟩,hq.1⟩
  intro inner
  have u := closure_minimal (inter_subset_right (s:=interior P) (t:=U)) cu hq.1
  have v : q ∉ V := fun hv => sep ⟨q,inner,u,hv⟩
  apply hq.2
  exact interior_maximal (s:=interior P ∩ U) (t:=interior P ∩ Vᶜ)
    (fun _ g => ⟨g.1,(cover g.1).resolve_right g.2⟩)
    (isOpen_interior.inter cv.isOpen_compl) ⟨inner,v⟩

theorem sector_meets {W : Set Plane} (near : W ∈ 𝓝 p)
    (sub : W ∩ P ⊆ closure T) (u : p ∈ closure (interior P ∩ U))
    (cover : interior P ⊆ U ∪ V) (cv : IsClosed V)
    (sep : ¬(interior P ∩ (U ∩ V)).Nonempty) (inside : T ⊆ interior P) :
    (T ∩ U).Nonempty := by
  obtain ⟨x,hx,g⟩ := (mem_closure_iff_frequently.mp u).and_eventually
    (show ∀ᶠ q in 𝓝 p, q ∈ W from near) |>.exists
  have z := sub ⟨g,interior_subset hx.1⟩
  have v : x ∉ V := fun h => sep ⟨x,hx.1,hx.2,h⟩
  obtain ⟨y,w,j⟩ := ((mem_closure_iff_frequently.mp z).and_eventually
    (show ∀ᶠ q in 𝓝 x, q ∉ V from cv.isOpen_compl.mem_nhds v)).exists
  exact ⟨y,w,(cover (inside w)).resolve_right j⟩

theorem connected_inside (reg : closure (interior P) = P) (orth : orthogonal P)
    (rim : IsConnected (frontier P)) : IsConnected (interior P) := by
  have ne : (interior P).Nonempty := by
    by_contra bad
    rw [not_nonempty_iff_eq_empty.mp bad,closure_empty] at reg
    have := rim.1
    rw [← reg,frontier_empty] at this
    exact not_nonempty_empty this
  refine ⟨ne,isPreconnected_closed_iff.mpr ?_⟩
  intro U V cu cv cover l r
  by_contra sep
  have back : interior P ⊆ V ∪ U := union_comm U V ▸ cover
  have ns : ¬ (interior P ∩ (V ∩ U)).Nonempty := by rwa [inter_comm V U]
  have cov : frontier P ⊆ closure (interior P ∩ U) ∪ closure (interior P ∩ V) := by
    rw [← closure_union,← inter_union_distrib_left,inter_eq_self_of_subset_left cover]
    exact frontier_subset_closure.trans (by rw [reg,← reg,closure_closure])
  obtain ⟨p,hp,x,y⟩ := isPreconnected_closed_iff.mp rim.2 _ _ isClosed_closure isClosed_closure
    cov (touch_rim cu cv cover l r sep) (touch_rim cv cu back r l ns)
  obtain ⟨W,T,w,c,t,z⟩ := nearby_sector (P:=P) (p:=p) (orth p hp)
  obtain ⟨q,hq,u,v⟩ := isPreconnected_closed_iff.mp c.2 U V cu cv (t.trans cover)
    (sector_meets w z x cover cv sep t) (sector_meets w z y back cu ns t)
  exact sep ⟨q,t hq,u,v⟩

theorem Cycles.regular {n : ℕ} (D : Cycles n) : regularJob D.Q :=
  ⟨connected_inside D.new_parts.regular D.cut_orthogonal D.one_boundary,D.new_parts.regular⟩

end SmallCover.Draft.Mesh.Surgery


