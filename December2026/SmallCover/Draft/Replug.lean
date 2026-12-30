import SmallCover.Draft.FrameExample

/-! Gluing a new branch onto a polygon. A closed part of a connected
frontier can be replaced by a connected detour through its attachment
points. No assumption on connectedness of the part left behind is needed. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {T : Type*} [TopologicalSpace T] {A B W P Q H L R : Set T}

theorem reconnect (ca : IsClosed A) (cw : IsClosed W)
    (old : IsConnected (A ∪ W)) (used : W.Nonempty)
    (link : A ∩ W ⊆ B) (new : IsConnected B) : IsConnected (A ∪ B) := by
  refine ⟨new.nonempty.mono subset_union_right,isPreconnected_closed_iff.mpr ?_⟩
  intro U V cu cv cover left right
  by_contra h
  have reject (X Y : Set T) (cx : IsClosed X) (cy : IsClosed Y)
      (cov : A ∪ B ⊆ X ∪ Y) (ny : ((A ∪ B) ∩ Y).Nonempty)
      (no : ¬ ((A ∪ B) ∩ (X ∩ Y)).Nonempty) (meet : (B ∩ X).Nonempty) : False := by
    have miss (z : T) (bz : z ∈ B) (yz : z ∈ Y) : False := by
      obtain ⟨w,bw,xw,yw⟩ := isPreconnected_closed_iff.mp new.2 X Y cx cy
        (subset_union_right.trans cov) meet ⟨z,bz,yz⟩
      exact no ⟨w,.inr bw,xw,yw⟩
    have c : A ∪ W ⊆ (X ∪ W) ∪ (Y ∩ A) := by
      rintro z (az|wz)
      · rcases cov (.inl az) with xz|yz
        · exact .inl (.inl xz)
        exact .inr ⟨yz,az⟩
      · exact .inl (.inr wz)
    obtain ⟨z,hz,yz⟩ := ny
    have az : z ∈ A := hz.resolve_right (fun bz => miss z bz yz)
    obtain ⟨w,hw⟩ := used
    obtain ⟨p,_,x,pY,pA⟩ := isPreconnected_closed_iff.mp old.2 _ _ (cx.union cw)
      (cy.inter ca) c ⟨w,.inr hw,.inr hw⟩ ⟨z,.inl az,yz,az⟩
    exact x.elim (fun px => no ⟨p,.inl pA,px,pY⟩) (fun pw => miss p (link ⟨pA,pw⟩) pY)
  obtain ⟨p,hp⟩ := new.nonempty
  rcases cover (.inr hp) with x|y
  · exact reject U V cu cv cover right h ⟨p,hp,x⟩
  · exact reject V U cv cu (by rwa [union_comm V U]) left (by rwa [inter_comm V U]) ⟨p,hp,y⟩

theorem boundary_formula (p : IsClosed P) (q : IsClosed Q) (b : IsClosed H)
    (sep : Disjoint P Q)
    (noSeam : interior (P ∪ Q ∪ H) = interior P ∪ interior Q ∪ interior H) :
    frontier (P ∪ Q ∪ H) = (frontier P \ interior H) ∪
      ((frontier Q \ interior H) ∪ (frontier H \ (interior P ∪ interior Q))) := by
  ext z
  have a : z ∈ P → z ∉ interior Q := fun x y => disjoint_left.mp sep x (interior_subset y)
  have c : z ∈ Q → z ∉ interior P := fun x y => disjoint_left.mp sep (interior_subset y) x
  simp only [frontier,((p.union q).union b).closure_eq,p.closure_eq,q.closure_eq,b.closure_eq,
    noSeam,mem_diff,mem_union]
  constructor
  · rintro ⟨(x|x)|x,h⟩
    · exact .inl ⟨⟨x,fun t => h (.inl (.inl t))⟩,fun t => h (.inr t)⟩
    · exact .inr (.inl ⟨⟨x,fun t => h (.inl (.inr t))⟩,fun t => h (.inr t)⟩)
    · exact .inr (.inr ⟨⟨x,fun t => h (.inr t)⟩,fun t => h (.inl t)⟩)
  · rintro (⟨⟨x,y⟩,h⟩|⟨⟨x,y⟩,h⟩|⟨⟨x,y⟩,h⟩)
    · exact ⟨.inl (.inl x),fun t => t.elim (fun q => q.elim y (a x)) h⟩
    · exact ⟨.inl (.inr x),fun t => t.elim (fun q => q.elim (c x) y) h⟩
    · exact ⟨.inr x,fun t => t.elim h y⟩

theorem bridge_frontier (p : IsClosed P) (q : IsClosed Q) (b : IsClosed H)
    (sep : Disjoint P Q)
    (noSeam : interior (P ∪ Q ∪ H) = interior P ∪ interior Q ∪ interior H)
    (old : IsConnected (frontier P)) (used : (frontier P ∩ H).Nonempty)
    (detour : IsConnected ((frontier Q \ interior H) ∪ (frontier H \ (interior P ∪ interior Q)))) :
    IsConnected (frontier (P ∪ Q ∪ H)) := by
  rw [boundary_formula p q b sep noSeam]
  refine reconnect (W:=frontier P ∩ H) (isClosed_frontier.sdiff isOpen_interior)
    (isClosed_frontier.inter b) ?_ used ?_ detour
  · have eq : (frontier P \ interior H) ∪ (frontier P ∩ H) = frontier P := by
      apply Subset.antisymm (union_subset (fun _ h => h.1) inter_subset_left)
      intro z hz
      by_cases h : z ∈ interior H
      · exact .inr ⟨hz,interior_subset h⟩
      · exact .inl ⟨hz,h⟩
    rwa [eq]
  · rintro z ⟨⟨hz,away⟩,_,hit⟩
    have zp : z ∈ P := p.closure_eq ▸ hz.1
    exact .inr ⟨⟨subset_closure hit,away⟩,fun h => h.elim hz.2
      (fun g => disjoint_left.mp sep zp (interior_subset g))⟩

end SmallCover.Draft.Mesh.Bars

