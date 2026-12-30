import SmallCover.Draft.RawSurface

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {x : Space} {p : Blade} {u : Bool}
def transverse (M : Set Space) (p : Blade) :=
  ∀ x ∈ plane p, ∃ L, germ M x L ∧ unitNormal p.1 ∉ Submodule.span ℝ L
theorem open_half (p : Blade) (u : Bool) : IsOpen (half p u) := by
  cases u
  · exact isOpen_lt (continuous_apply _) continuous_const
  exact isOpen_lt continuous_const (continuous_apply _)

theorem plane_free (h : x ∈ plane p) (u : Bool) : x ∉ half p u := by
  have t : x p.1 = (p.2:ℝ) := h
  cases u <;> simp [half,t]

theorem plane_test : x ∈ closure (half p u) ↔ x ∈ half p u ∨ x ∈ plane p := by
  constructor
  · intro h
    refine or_iff_not_imp_left.mpr fun a => rim p u ?_
    rw [(open_half p u).frontier_eq]
    exact ⟨h,a⟩
  exact fun h => h.elim (fun m => subset_closure m) (fun m => plane_closure m u)

theorem regular_half (p : Blade) (u : Bool) : interior (closure (half p u)) = half p u := by
  refine Subset.antisymm ?_ ((open_half p u).interior_eq.symm.subset.trans
    (interior_mono subset_closure))
  intro x m
  rcases plane_test.mp (interior_subset m) with h|h
  · exact h
  obtain ⟨y,t,v⟩ := mem_closure_iff.mp (plane_closure h (!u)) _ isOpen_interior m
  rcases plane_test.mp (interior_subset t) with q|q
  · cases u <;> simp [half] at v q <;> linarith
  exact (plane_free q _ v).elim

theorem regular (h : interior (closure M) = M) (op : IsOpen M) (p : Blade) (u : Bool) :
    interior (closure (M ∩ half p u)) = M ∩ half p u := by
  refine Subset.antisymm (subset_inter ?_ ?_) ((op.inter (open_half p u)).interior_eq.symm.subset.trans
    (interior_mono subset_closure))
  · exact (interior_mono (closure_mono inter_subset_left)).trans h.subset
  exact (interior_mono (closure_mono inter_subset_right)).trans (regular_half p u).subset

/-- An old boundary point on the cutting plane can be approached through
material strictly on either side. The translation avoids all local carriers. -/
theorem approach (op : IsOpen M) (a : transverse M p)
    (m : x ∈ plane p) (t : x ∈ closure M) (u : Bool) : x ∈ closure (M ∩ half p u) := by
  obtain ⟨L,⟨fin,nz,car⟩,bad⟩ := a x m
  apply mem_closure_iff.mpr
  intro W ow wx
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (car.and (ow.mem_nhds wx))
  let U := Metric.ball x r
  obtain ⟨v,⟨near,side⟩,invar⟩ := slide_point m u bad hr
  let B := U ∩ (fun z => z+v) ⁻¹' (U ∩ half p u)
  have bo : IsOpen B := Metric.isOpen_ball.inter ((Metric.isOpen_ball.inter
    (open_half p u)).preimage (continuous_id.add continuous_const))
  obtain ⟨z,⟨⟨zu,⟨zt,zs⟩⟩,zm⟩,g⟩ := dense_clear L fin nz x (bo.inter op)
    (mem_closure_iff.mp t B bo ⟨Metric.mem_ball_self hr,near,side⟩)
  have avoid : ∀ w ∈ segment ℝ z (z+v), w ∉ frontier M := by
    intro w mw fw
    obtain ⟨n,hn,eq⟩ := (inside ((convex_ball x r).segment_subset zu zt mw)).1 fw
    apply g n hn
    obtain ⟨s,q,_,_,eq',rfl⟩ := mw
    simp only [← value,map_add,map_smul,invar n hn,add_zero,← add_smul,eq',one_smul] at eq
    exact eq
  have join := Ray.same_side (convex_segment (𝕜:=ℝ) z (z+v)).isPreconnected avoid
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [op.interior_eq] at join
  exact ⟨_,(inside zt).2,join.mp zm,zs⟩

theorem exact_closure (op : IsOpen M) (a : transverse M p) (u : Bool) :
    closure (M ∩ half p u) = closure M ∩ closure (half p u) := by
  refine Subset.antisymm (subset_inter (closure_mono inter_subset_left)
    (closure_mono inter_subset_right)) ?_
  rintro x ⟨h,t⟩
  rcases plane_test.mp t with m|m
  · rw [inter_comm M]
    exact (open_half p u).inter_closure ⟨m,h⟩
  exact approach op a m h u

theorem boundary (op : IsOpen M) (a : transverse M p) (u : Bool) :
    frontier (M ∩ half p u) =
      (frontier M ∩ closure (half p u)) ∪ (closure M ∩ plane p) := by
  rw [(op.inter (open_half p u)).frontier_eq,exact_closure op a,op.frontier_eq]
  ext x
  constructor
  · rintro ⟨⟨h,t⟩,n⟩
    rcases plane_test.mp t with m|m
    · exact Or.inl ⟨⟨h,fun v => n ⟨v,m⟩⟩,t⟩
    exact Or.inr ⟨h,m⟩
  rintro (⟨⟨h,n⟩,t⟩|⟨h,t⟩)
  · exact ⟨⟨h,t⟩,fun b => n b.1⟩
  exact ⟨⟨h,plane_closure t u⟩,fun b => plane_free t _ b.2⟩

end SmallCover.Draft.Clip.Position.Raw

