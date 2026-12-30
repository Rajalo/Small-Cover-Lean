import SmallCover.Draft.FanFaces
import SmallCover.Draft.FanExit
import SmallCover.Draft.FanDimension

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

variable {P S : Set Space} [Finite J]

structure Samples (D : Atlas J) (S : Set Space) : Prop where
  pick : ∀ x, ∃ a ∈ S, key D x = key D a
  unique : InjOn (key D) S

/-- Away from isolated samples and all their connecting segments, two
successive radial projections already produce a full triangle. -/
theorem generic_point (s : Samples D S) (h : marked D P) (cp : IsCompact P)
    (m : x ∈ frontier P) (avoid : ∀ a ∈ S, ∀ b ∈ S, x ∉ segment ℝ a b) :
    ∃ a b c, Flag D S a b c ∧ a ∈ frontier P ∧ x ∈ convexHull ℝ {a,b,c} := by
  have r := h.front cp.isClosed
  have f : IsCompact (frontier P) := cp.of_isClosed_subset isClosed_frontier
    (frontier_subset_iff_isClosed.mpr cp.isClosed)
  obtain ⟨a,sa,ga⟩ := s.pick x
  have ma := (r x a ga).mp m
  have nx : x ≠ a := by
    rintro rfl;exact avoid x sa x sa (left_mem_segment _ _ _)
  obtain ⟨y,dy,xy⟩ := exit ga nx (bounded r f ma)
  obtain ⟨b,sb,gb⟩ := s.pick y
  have ab : drop D a b := by unfold drop down at *; rwa [← gb]
  have mb := r.descend isClosed_frontier ma ab.1
  have ny : y ≠ b := by
    rintro rfl;exact avoid a sa y sb (openSegment_subset_segment _ _ _ xy)
  obtain ⟨z,dz,yz⟩ := exit gb ny (bounded r f mb)
  obtain ⟨c,sc,gc⟩ := s.pick z
  have bc : drop D b c := by unfold drop down at *; rwa [← gc]
  have cz : z = c := by
    by_contra ne
    have mc := r.descend isClosed_frontier mb bc.1
    obtain ⟨d,e,_⟩ := exit gc ne (bounded r f mc)
    exact e.2 (final_level h cp.isClosed ma ab bc e.1)
  subst z
  refine ⟨a,b,c,⟨sa,sb,sc,ab,bc⟩,ma,?_⟩
  have sub := subset_convexHull ℝ ({a,b,c} : Set Space)
  have cv := convex_convexHull ℝ ({a,b,c} : Set Space)
  exact cv.segment_subset (sub (by simp : a ∈ ({a,b,c} : Set Space)))
    (cv.segment_subset (sub (by simp : b ∈ ({a,b,c} : Set Space)))
      (sub (by simp : c ∈ ({a,b,c} : Set Space))) (openSegment_subset_segment _ _ _ yz))
    (openSegment_subset_segment _ _ _ xy)

open Complex3 in
omit [Finite J] in
theorem dense_rim (fin : S.Finite) (reg : closure (interior P) = P) (m : x ∈ frontier P)
    {U : Set Space} (op : IsOpen U) (o : x ∈ U) :
    ∃ y ∈ U, y ∈ frontier P ∧ ∀ a ∈ S, ∀ b ∈ S, y ∉ segment ℝ a b := by
  letI := fin.fintype
  let e : (↥S × ↥S) → Rod := fun k => (k.1.val,k.2.val)
  have cl : IsClosed P := by rw [← reg];exact isClosed_closure
  obtain ⟨δ,d,l⟩ := Metric.isOpen_iff.mp op _ o
  have q : x ∈ closure (interior P) := by rw [reg];exact frontier_subset_iff_isClosed.mpr cl m
  have w : x ∈ closure Pᶜ := by rw [closure_compl];exact m.2
  have b : IsOpen (Metric.ball x δ) := Metric.isOpen_ball
  have mx := Metric.mem_ball_self d (x:=x)
  obtain ⟨a,⟨ga,ha⟩,ua⟩ := find_free e (b.inter isOpen_interior)
    (mem_closure_iff.mp q _ b mx)
  obtain ⟨z,⟨gz,hz⟩,uz⟩ := find_free e (b.inter cl.isOpen_compl)
    (mem_closure_iff.mp w _ b mx)
  obtain ⟨W,c,aw,zw,sub,clr⟩ := detour b (convex_ball x δ) ga gz ua uz
  have k : ∃ y ∈ W, y ∈ frontier P := by
    by_contra! no
    have v : W ⊆ interior P ∪ Pᶜ := by
      intro y hy
      by_cases ty : y ∈ P
      · exact .inl (by_contradiction (fun t => no y hy ⟨subset_closure ty,t⟩))
      exact .inr ty
    have j := c.subset_left_of_subset_union isOpen_interior cl.isOpen_compl
      (disjoint_left.mpr fun y u e' => e' (interior_subset u)) v ⟨a,aw,ha⟩
    exact hz (interior_subset (j zw))
  obtain ⟨y,wy,g⟩ := k
  exact ⟨y,l (sub wy),g,fun i hi j hj => clr y wy (⟨i,hi⟩,⟨j,hj⟩)⟩

end SmallCover.Draft.Stars.Fans

