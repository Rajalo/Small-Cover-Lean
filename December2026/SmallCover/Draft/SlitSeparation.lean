import SmallCover.Draft.SlitTree

/-! A separation of the new boundary would assign two colors to it.
Extend a color across any rectangle whose surviving banks have that
color. A lowest rectangle with different bank colors would separate the
uncut arc of its own hole. This argument handles simultaneous cuts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {n : ℕ} {Q U V : Set Plane} {X : Fin n → Set Plane}
    {R : Option (Fin n) → Set Plane} {b : Fin n → ℝ}

def paint (Q : Set Plane) (X : Fin n → Set Plane) (U : Set Plane) :=
  Q ∩ U ∪ ⋃ i ∈ {i | Q ∩ X i ⊆ U}, X i

theorem paint_agree (X : Fin n → Set Plane) : Q ∩ paint Q X U ⊆ U := by
  rintro p ⟨hq,g|h⟩
  · exact g.2
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp h
  exact hi ⟨hq,u⟩

theorem Cuts.mark (h : Cuts R X b Q) (i : Fin n) : (Q ∩ X i).Nonempty := by
  obtain ⟨p,u,v⟩ := h.fromBelow i
  refine ⟨p,?_,u⟩
  rcases h.loss i v with z|z
  · exact z
  obtain ⟨j,g,y⟩ := mem_iUnion₂.mp z
  exact False.elim (disjoint_left.mp (h.apart j i (fun e => g.ne (congrArg b e))) y u)

theorem Cuts.extended (h : Cuts R X b Q) (cu : IsClosed U) : IsClosed (paint Q X U) :=
  (h.closed.inter cu).union ((toFinite {i | Q ∩ X i ⊆ U}).isClosed_biUnion
    fun i _ => (h.blocks i).1)

theorem Cuts.no_mix (h : Cuts R X b Q) (sep : ¬ (Q ∩ (U ∩ V)).Nonempty) :
    Disjoint (paint Q X U) (paint Q X V) := by
  apply disjoint_left.mpr
  intro p hp hq
  have off : p ∉ Q := fun g => sep ⟨p,g,paint_agree X ⟨g,hp⟩,paint_agree X ⟨g,hq⟩⟩
  obtain ⟨i,hi,u⟩ := mem_iUnion₂.mp (hp.resolve_left fun e => off e.1)
  obtain ⟨j,hj,v⟩ := mem_iUnion₂.mp (hq.resolve_left fun e => off e.1)
  have e : i = j := by_contra fun ne => disjoint_left.mp (h.apart i j ne) u v
  subst j
  obtain ⟨z,hz⟩ := h.mark i
  exact sep ⟨z,hz.1,hi hz,hj hz⟩

theorem Cuts.uniform (h : Cuts R X b Q) (cu : IsClosed U) (cv : IsClosed V)
    (cov : Q ⊆ U ∪ V) (sep : ¬ (Q ∩ (U ∩ V)).Nonempty) (i : Fin n) :
    Q ∩ X i ⊆ U ∨ Q ∩ X i ⊆ V := by
  let A := paint Q X U
  let B := paint Q X V
  have cover : Q ⊆ A ∪ B := by
    intro p hp
    exact (cov hp).elim (fun u => .inl (.inl ⟨hp,u⟩)) (fun v => .inr (.inl ⟨hp,v⟩))
  have choose {T : Set Plane} (c : IsConnected T) (t : T ⊆ A ∪ B) :=
    one_side c (h.extended cu) (h.extended cv) t (h.no_mix sep)
  by_contra bad
  let D := Finset.univ.filter fun j : Fin n => ¬ (Q ∩ X j ⊆ U ∨ Q ∩ X j ⊆ V)
  obtain ⟨j,hj,m⟩ := Finset.exists_min_image D b
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
  have sub : R (some j) ⊆ A ∪ B := by
    intro p hp
    rcases h.loss j hp with q|x
    · exact cover q
    obtain ⟨k,g,y⟩ := mem_iUnion₂.mp x
    have mono : Q ∩ X k ⊆ U ∨ Q ∩ X k ⊆ V := by
      by_contra d
      exact not_le_of_gt g (m k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,d⟩))
    rcases mono with a|a
    · exact .inl (.inr (mem_iUnion₂.mpr ⟨k,a,y⟩))
    · exact .inr (.inr (mem_iUnion₂.mpr ⟨k,a,y⟩))
  have same (p : Plane) (hp : p ∈ Q ∩ X j) :
      (R (some j) ⊆ A → p ∈ U) ∧ (R (some j) ⊆ B → p ∈ V) := by
    obtain ⟨T,t,c,z,q,w,r⟩ := h.sides j p hp
    rcases choose c (t.trans (inter_subset_left.trans cover)) with a|a
    · exact ⟨fun _ => paint_agree X ⟨hp.1,a z⟩,
        fun d => False.elim (disjoint_left.mp (h.no_mix sep) (a w) (d r))⟩
    · exact ⟨fun d => False.elim (disjoint_left.mp (h.no_mix sep) (d r) (a w)),
        fun _ => paint_agree X ⟨hp.1,a z⟩⟩
  apply (Finset.mem_filter.mp hj).2
  rcases choose (h.arcs _) sub with a|a
  · exact .inl (fun p hp => (same p hp).1 a)
  · exact .inr (fun p hp => (same p hp).2 a)

theorem Cuts.connected (h : Cuts R X b Q) : IsConnected Q := by
  have non : Q.Nonempty := by
    obtain ⟨p,hp⟩ := (h.arcs none).1
    rcases h.root hp with u|u
    · exact ⟨p,u⟩
    obtain ⟨i,_⟩ := mem_iUnion.mp u
    exact (h.mark i).mono inter_subset_left
  refine ⟨non,isPreconnected_closed_iff.mpr ?_⟩
  intro U V cu cv cov l r
  by_contra sep
  have full : filled R X ⊆ paint Q X U ∪ paint Q X V := by
    have total : filled R X ⊆ Q ∪ ⋃ i, X i := by
      apply union_subset _ subset_union_right
      apply iUnion_subset
      rintro (_|j)
      · exact h.root
      intro x hx
      rcases h.loss j hx with z|z
      · exact .inl z
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp z
      exact .inr (mem_iUnion.mpr ⟨i,hi⟩)
    intro x hx
    rcases total hx with q|q
    · exact (cov q).elim (fun u => .inl (.inl ⟨q,u⟩)) (fun v => .inr (.inl ⟨q,v⟩))
    obtain ⟨i,xi⟩ := mem_iUnion.mp q
    rcases h.uniform cu cv cov sep i with a|a
    · exact .inl (.inr (mem_iUnion₂.mpr ⟨i,a,xi⟩))
    exact .inr (.inr (mem_iUnion₂.mpr ⟨i,a,xi⟩))
  rcases one_side h.filled_connected (h.extended cu) (h.extended cv) full (h.no_mix sep) with a|a
  · obtain ⟨p,hp,pv⟩ := r
    exact sep ⟨p,hp,paint_agree X ⟨hp,a (h.inside hp)⟩,pv⟩
  obtain ⟨p,hp,pu⟩ := l
  exact sep ⟨p,hp,pu,paint_agree X ⟨hp,a (h.inside hp)⟩⟩

end SmallCover.Draft.Mesh.Surgery

