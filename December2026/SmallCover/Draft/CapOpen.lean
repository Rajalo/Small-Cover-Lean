import SmallCover.Draft.SlideCap

/-! Openness across a transverse cut. If an entire local half-ball lies in the material, so does a neighborhood of its center. Use density before applying the regular-open hypothesis. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Filter Topology
variable {D V : Surface} {f : Facet} {x : Space} {p : Blade} {u : Bool}

def acrossPlane (D : Surface) (p : Blade) :=
  ∀ x ∈ plane p, ∃ L, germ D.material x L ∧ unitNormal p.1 ∉ Submodule.span ℝ L

theorem extends_across (e : Embedded D) (a : acrossPlane D p) (m : x ∈ plane p)
    (h : ∀ᶠ y in 𝓝 x, y ∈ half p u → y ∈ D.material) : x ∈ D.material := by
  obtain ⟨L,⟨fin,nz,car⟩,bad⟩ := a x m
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (car.and h)
  let U := Metric.ball x r
  obtain ⟨v,⟨near,side⟩,invar⟩ := slide_point m u bad hr
  let B := U ∩ (fun z => z+v) ⁻¹' (U ∩ half p u)
  have op : IsOpen (half p u) := by
    cases u
    · exact isOpen_lt (continuous_apply p.1) continuous_const
    exact isOpen_lt continuous_const (continuous_apply p.1)
  have bo : IsOpen B := Metric.isOpen_ball.inter ((Metric.isOpen_ball.inter op).preimage
    (continuous_id.add continuous_const))
  have xm : x ∈ B := ⟨Metric.mem_ball_self hr,near,side⟩
  apply e.solid.subset
  refine interior_maximal ?_ bo xm
  intro y my
  apply mem_closure_iff.mpr
  intro W ow yw
  obtain ⟨z,⟨zw,zu,⟨zt,zs⟩⟩,g⟩ := dense_clear L fin nz x (ow.inter bo) ⟨y,yw,my⟩
  have good : z+v ∈ D.material := (inside zt).2 zs
  have avoid : ∀ w ∈ segment ℝ z (z+v), w ∉ frontier D.material := by
    intro w mw fw
    obtain ⟨n,hn,eq⟩ := (inside ((convex_ball x r).segment_subset zu zt mw)).1 fw
    apply g n hn
    obtain ⟨s,t,_,_,eq',rfl⟩ := mw
    simp only [← value,map_add,map_smul,invar n hn,add_zero,← add_smul,eq',one_smul] at eq
    exact eq
  have join := Ray.same_side (convex_segment (𝕜:=ℝ) z (z+v)).isPreconnected avoid
    (left_mem_segment _ _ _) (right_mem_segment _ _ _)
  rw [D.op.interior_eq] at join
  exact ⟨_,zw,join.mpr good⟩

theorem cap_open (e : Embedded D) (a : acrossPlane D p)
    (ev : Embedded V) (shape : V.material = D.material ∩ half p u)
    (m : f ∈ faceList V) (g : panel f ⊆ plane p) : heart f ⊆ D.material := by
  intro z hz
  apply extends_across (u:=u) e a (g (heart_inside _ hz))
  obtain ⟨i,j,k,t,q,r,s,rfl⟩ := hz
  filter_upwards [ev.outward f m i j k t q r s] with y fy hy
  exact (shape.subset (fy.mpr ((direction_of_shape ev shape m g y).mpr hy))).1

end SmallCover.Draft.Clip.Position
