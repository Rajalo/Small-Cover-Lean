import SmallCover.Draft.RawFaces

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

theorem segment_blend {a b x : Space} (m : x ∈ segment ℝ a b) :
    ∃ t ∈ Icc (0:ℝ) 1, x = blend a b t := by
  obtain ⟨u,v,r,s,h,rfl⟩ := m
  refine ⟨v,⟨s,by linarith⟩,?_⟩
  funext i
  simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,blend,show 1-v=u by linarith]

theorem bary {x} (m : x ∈ panel f) :
    ∃ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, x = blend f.1 (blend f.2.1 f.2.2 t) u := by
  obtain ⟨y,h,k⟩ := Fans.split_hull (a:=f.1) (b:=f.2.1) (c:=f.2.2) m
  obtain ⟨t,r,rfl⟩ := segment_blend h
  exact ⟨_,r,segment_blend k⟩

def points (L : List Facet) : Finset Space := L.toFinset.biUnion fun f => {f.1,f.2.1,f.2.2}
theorem exactly (L : List Facet) : (↑(points L) : Set Space) = ⋃ f ∈ L, corners f := by
  ext x
  simp [points,corners]
theorem point_count (L : List Facet) : (points L).card ≤ 3*L.length := by
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (g:=fun _ => 3) (fun i _ =>
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two))).trans
  simpa [mul_comm] using Nat.mul_le_mul_left 3 (List.toFinset_card_le L)

variable (S : Sheet M L)
include S
theorem regroup : ((List.finRange (tags M L).card).flatMap (rows M L)).Perm L := by
  have nd : L.Nodup := S.shared.imp fun h e => h.1 (congrArg panel e)
  have nm : ((List.finRange (tags M L).card).flatMap (rows M L)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun _ _ => nd.filter _, (List.nodup_finRange _).imp ?_⟩
    intro i j ne f a b
    exact ne (skin_inj ((row.mp a).2.symm.trans (row.mp b).2))
  apply (List.perm_ext_iff_of_nodup nm nd).mpr
  intro f
  simp only [List.mem_flatMap,List.mem_finRange,true_and]
  exact ⟨fun ⟨_,a⟩ => (row.mp a).1,locate M⟩

theorem linear : (tags M L).card +
    (∑ i, ((points (rows M L i)).card + (rows M L i).length)) ≤ 5*L.length := by
  have e := (regroup S).length_eq
  rw [List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange] at e
  have u : (tags M L).card ≤ L.length := Finset.card_image_le.trans (List.toFinset_card_le _)
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point_count (rows M L i))
  rw [← Finset.mul_sum,e] at h
  rw [Finset.sum_add_distrib,e]
  omega

def panels (S : Sheet M L) (i : Id M L) {A : Set Space} (eq : A = skin M L i) : Panels A where
  verts := points (rows M L i)
  ne := by
    obtain ⟨f,t,_⟩ := anchor i
    refine ⟨f.1,?_⟩
    rw [← Finset.mem_coe,exactly]
    exact mem_iUnion₂.mpr ⟨f,t,by simp [corners]⟩
  onSurface := by
    rw [eq, partition S]
    intro x m
    rw [← Finset.mem_coe,exactly] at m
    obtain ⟨f,l,a⟩ := mem_iUnion₂.mp m
    exact mem_iUnion₂.mpr ⟨f,l,subset_convexHull ℝ _ a⟩
  filled := by
    rw [eq, partition S]
    intro x m
    obtain ⟨f,l,h⟩ := mem_iUnion₂.mp m
    have v : corners f ⊆ ↑(points (rows M L i)) := by
      rw [exactly];exact fun _ a => mem_iUnion₂.mpr ⟨f,l,a⟩
    exact ⟨_,v (show f.1 ∈ corners f by simp [corners]),_,
      v (show f.2.1 ∈ corners f by simp [corners]),_,
      v (show f.2.2 ∈ corners f by simp [corners]),bary h⟩

end SmallCover.Draft.Clip.Position.Raw
