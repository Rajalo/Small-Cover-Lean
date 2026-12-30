import SmallCover.Draft.ProjectionEnds

/-! Exterior evidence on a voxel face determines its orientation. All extrema needed by the stream can be read on the outer shell, with no assignment of cavity surfaces to atoms. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Stars
namespace Collars
variable {S : Type} (F : Collars S) {M : Set Space} {s : S}

theorem rim_band : frontier (F.inn s) ⊆ F.band s := by
  intro x hx
  apply F.surrounds s
  rintro (h|h)
  · exact hx.2 ((F.inside s).interior_eq.symm ▸ h)
  obtain ⟨y,hy,k⟩ := (mem_closure_iff.mp hx.1) (F.out s) (F.outside s) h
  exact disjoint_left.mp (F.apart s) k hy

theorem rim_limits : frontier (F.inn s) ⊆ closure (F.inner s).val := by
  intro x hx
  exact closure_mono (F.inner_sub s)
    ((F.wide s).inter_closure ⟨F.rim_band hx,hx.1⟩)

theorem face_orientation (op : IsOpen M) (w : F.free = M ∪ (closure M)ᶜ)
    {a : Space} {b : ℝ} (cap : M ⊆ Grid.box a b)
    (co : IsCompact (closure (F.inn s))) (rim : frontier (F.inn s) ⊆ Grid.box a b)
    {x y} (hx : x ∈ F.band s) (hm : x ∈ M) (hy : y ∈ F.band s)
    (out : y ∉ Grid.box a b) (free_y : y ∈ F.free) :
    x ∈ (F.inner s).val ∧ (F.inner s).val ∈ rooms M := by
  have yw := mem_iInter.mp free_y s
  have yo := yw.resolve_left fun e => out (inside_box (F.inside s) co rim e)
  have xw : x ∈ F.free := by rw [w]; exact Or.inl hm
  have xi : x ∈ F.inn s := by
    apply (mem_iInter.mp xw s).resolve_right
    intro g
    have t := F.material_room op w _ (F.outer_sub s ⟨hx,g⟩) hm
    exact out (cap ((room_info op ⟨_,t⟩).2.2 (F.outer_sub s ⟨hy,yo⟩)))
  have u := F.inner_sub s ⟨hx,xi⟩
  exact ⟨u,F.material_room op w _ u hm⟩

variable [Finite S]
theorem outer_projection (co : IsCompact (closure (F.inn s))) (j : Fin 3) :
    ∃ x ∈ frontier (F.inn s), ∃ y ∈ frontier (F.inn s), x j < y j ∧
      (fun z : Space => z j) '' (F.inner s).val = Ioo (x j) (y j) := by
  obtain ⟨p,hp⟩ := (F.twoIn s).nonempty
  obtain ⟨x,hx,y,hy,e,_⟩ := frontier_ends (F.inside s) co ⟨p,hp.2⟩ j
  have g : (F.inner s).val ⊆ F.inn s := F.diagram.yes s
  refine ⟨x,hx,y,hy,(e p hp.2).1.trans (e p hp.2).2, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact e _ (g hz)
  intro r hr
  let f := fun z : Space => z j
  have con : Continuous f := continuous_apply _
  obtain ⟨v,hv,vr⟩ := (mem_closure_iff.mp (F.rim_limits hx)) (f ⁻¹' Iio r)
    (isOpen_Iio.preimage con) hr.1
  obtain ⟨z,hz,zr⟩ := (mem_closure_iff.mp (F.rim_limits hy)) (f ⁻¹' Ioi r)
    (isOpen_Ioi.preimage con) hr.2
  have c := (room_info F.free_open (F.inner s)).2.1
  exact c.isPreconnected.intermediate_value vr zr con.continuousOn
    ⟨(show f v < r from hv).le,(show r < f z from hz).le⟩
end Collars

end SmallCover.Draft.Clip
