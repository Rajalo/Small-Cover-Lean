import SmallCover.Draft.OverlayFaces

/-! The triangle filter is exact even at lower-dimensional contacts. A boundary point has both colors in its star. Every path between them has an interface at that point. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Grid Events
namespace Complex3
variable {I : Type} {T : Complex3 I} {F : I → Set Space} {ids : List I}

theorem frontier_triangle (h : T.Valid F) (all : ∀ i, i ∈ ids)
    (reg : closure (interior (⋃ i, F i)) = ⋃ i, F i)
    {x : Space} (hx : x ∈ frontier (⋃ i, F i)) :
    ∃ f ∈ T.extract ids, x ∈ faceSet (T.tri f) := by
  let S := ⋃ i, F i
  have cl : IsClosed S := by unfold S; rw [← reg]; exact isClosed_closure
  have a : x ∈ S := frontier_subset_iff_isClosed.mpr cl hx
  have b : x ∈ closure Sᶜ := by rw [closure_compl]; exact hx.2
  have c : x ∈ T.window := by
    obtain ⟨i,e⟩ := mem_iUnion.mp a
    exact h.large i e
  obtain ⟨i,r⟩ := chamber_near h (U:=interior S) isOpen_interior c (by rwa [reg])
  obtain ⟨j,t⟩ := chamber_near h cl.isOpen_compl c b
  apply seam_between (h.star x c i j (closure_mono inter_subset_right r)
    (closure_mono inter_subset_right t))
  obtain ⟨y,_,u,v⟩ := mem_closure_iff.mp r univ isOpen_univ (mem_univ _)
  obtain ⟨z,_,e,g⟩ := mem_closure_iff.mp t univ isOpen_univ (mem_univ _)
  intro eq
  exact e ((paint_iff h all j g).mp (eq ▸ (paint_iff h all i v).mpr (interior_subset u)))

theorem triangle_subset (h : T.Valid F) (all : ∀ i, i ∈ ids)
    {f} (hf : f ∈ T.extract ids) :
    faceSet (T.tri f) ⊆ frontier (⋃ i, F i) := by
  intro x hx
  have n : T.paint ids (T.left f) ≠ T.paint ids (T.right f) := by
    simpa [seam] using (List.mem_filter.mp hf).2
  obtain ⟨a,b⟩ := h.faces f hx
  have inS (i) (m : x ∈ closure (T.region i)) (e : T.paint ids i = true) :
      x ∈ closure (⋃ i, F i) :=
    closure_mono (fun _ z => (paint_iff h all i z).mp e) m
  have outS (i) (m : x ∈ closure (T.region i)) (e : T.paint ids i ≠ true) :
      x ∉ interior (⋃ i, F i) := by
    intro p
    obtain ⟨z,u,v⟩ := mem_closure_iff.mp m _ isOpen_interior p
    exact e ((paint_iff h all i v).mpr (interior_subset u))
  by_cases l : T.paint ids (T.left f) = true
  · exact ⟨inS _ a l,outS _ b (fun g => n (l.trans g.symm))⟩
  have r : T.paint ids (T.right f) = true := by
    cases e : T.paint ids (T.left f) <;> cases g : T.paint ids (T.right f) <;> simp_all only [ne_eq,not_true_eq_false,Bool.false_eq_true,not_false_eq_true]
  exact ⟨inS _ b r,outS _ a l⟩

def boundaryList (T : Complex3 I) (ids : List I) :=
  (T.extract ids).map T.tri

structure MeshOf (L : List Triple) (P : Set Space) : Prop where
  regular : closure (interior P) = P
  front : ∀ x, x ∈ frontier P ↔ ∃ p ∈ L, x ∈ faceSet p
  proper : ∀ p ∈ L, ∃ j, faceNormal (tripleFrame p) j ≠ 0
  pairs : L.Pairwise (fun p q => commonFaces p q ∧ faceSet p ≠ faceSet q)

theorem exact_boundary (h : T.Valid F) (all : ∀ i, i ∈ ids)
    (reg : closure (interior (⋃ i, F i)) = ⋃ i, F i) :
    MeshOf (T.boundaryList ids) (⋃ i, F i) ∧ (T.boundaryList ids).length ≤ T.walls := by
  constructor
  · refine ⟨reg,?_,?_,?_⟩
    · intro x
      constructor
      · intro hx
        obtain ⟨f,u,r⟩ := frontier_triangle h all reg hx
        exact ⟨_,List.mem_map.mpr ⟨f,u,rfl⟩,r⟩
      rintro ⟨p,m,g⟩
      obtain ⟨f,e,rfl⟩ := List.mem_map.mp m
      exact triangle_subset h all e g
    · intro p m
      obtain ⟨f,_,rfl⟩ := List.mem_map.mp m
      exact h.proper f
    rw [boundaryList,List.pairwise_map]
    have d : (T.extract ids).Nodup := (List.nodup_finRange _).filter _
    exact List.Pairwise.imp (fun {f g} e => h.compatible f g e) d
  rw [boundaryList,List.length_map]
  exact (List.length_filter_le _ _).trans List.length_finRange.le
end Complex3

end SmallCover.Draft.Stars
