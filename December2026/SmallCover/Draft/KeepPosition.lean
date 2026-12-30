import SmallCover.Draft.PlaneCriterion

/-! Preservation under a cut. At points on a fresh cap its normal leaves the set of free coordinates. Away from the cap no new plane is needed. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set Filter Topology
namespace Position
variable {M : Set Space} {x : Space} {p : Blade} {L : Set Space}

theorem past_plane (g : germ M x L) (e : x ∉ plane p) (u) :
    germ (M ∩ half p u) x L := by
  refine ⟨g.1,g.2.1,?_⟩
  have o : IsClosed (plane p) := isClosed_eq (continuous_apply _) continuous_const
  filter_upwards [g.2.2,o.isOpen_compl.mem_nhds e] with y m a r
  rcases frontier_inter_subset _ _ r with r|r
  · exact m r.1
  exact (a (rim p u r.2)).elim

theorem at_plane (g : germ M x L) (e : x ∈ plane p) (u) :
    germ (M ∩ half p u) x (insert (unitNormal p.1) L) := by
  refine ⟨g.1.insert _,?_,?_⟩
  · rintro n (rfl|m)
    · exact unit_ne _
    exact g.2.1 n m
  filter_upwards [g.2.2] with y m r
  rcases frontier_inter_subset _ _ r with r|r
  · obtain ⟨n,l,a⟩ := m r.1
    exact ⟨n,Or.inr l,a⟩
  refine ⟨_,Or.inl rfl,?_⟩
  rw [unit_val,unit_val]
  exact (show y p.1 = (p.2:ℝ) from rim p u r.2).trans (Eq.symm e)

theorem preserved (ok : position M) (p : Blade) (u) : position (M ∩ half p u) := by
  by_cases tr : ∃ w, M ⊆ half p w
  · obtain ⟨w,a⟩ := tr
    exact simple_case w a ok u
  intro x
  obtain ⟨L,g,k⟩ := ok x
  by_cases e : x ∈ plane p
  · have f : p.1 ∈ free M x := ⟨p.2,e,not_exists.mp tr⟩
    refine ⟨_,at_plane g e u,?_⟩
    intro n l s
    obtain ⟨a,z,m,rfl⟩ := Submodule.mem_span_insert.mp l
    have zero : z = 0 := by
      apply k z m
      intro j hj
      have ne : p.1 ≠ j := fun d => hj (d ▸ f)
      have r := s j (fun r => hj (free_sub _ _ _ r))
      simpa [unitNormal,ne] using r
    rw [zero,add_zero] at s ⊢
    have w := s p.1 (locked e u)
    have a0 : a = 0 := by simpa [unitNormal] using w
    rw [a0,zero_smul]
  exact ⟨_,past_plane g e u,fun n m r => k n m (fun j a => r _ fun t => a (free_sub _ _ _ t))⟩
end Position

end SmallCover.Draft.Clip
