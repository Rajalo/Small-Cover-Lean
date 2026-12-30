import SmallCover.Draft.PhysicalGrid

/-! For an oriented output mesh every listed triangle is on its frontier. A triangle in both clipped boundaries is necessarily coplanar. A lower triangle meeting the old material lies entirely on the cutting plane. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Filter Topology
variable {D V : Surface} {p : Blade} {f : Facet} {u : Bool}

theorem panel_boundary (ev : Embedded V) (m : f ∈ faceList V) :
    panel f ⊆ frontier V.material := by
  obtain ⟨s,_,g⟩ := List.mem_flatMap.mp m
  rw [← V.walls]
  exact fun y a => mem_iUnion.mpr ⟨s,by rw [ev.mesh]; exact mem_iUnion₂.mpr ⟨_,g,a⟩⟩

theorem closed_side {x} (shape : V.material = D.material ∩ half p u)
    (h : x ∈ frontier V.material) :
    if u then (p.2:ℝ) ≤ x p.1 else x p.1 ≤ (p.2:ℝ) := by
  have a : x ∈ closure (half p u) :=
    closure_mono (shape.subset.trans inter_subset_right) h.1
  cases u
  · exact (closure_minimal (show half p false ⊆ {z | z p.1 ≤ (p.2:ℝ)} from fun z g =>
      (show z p.1 < (p.2:ℝ) from g).le) (isClosed_le (continuous_apply _) continuous_const)) a
  exact (closure_minimal (show half p true ⊆ {z | (p.2:ℝ) ≤ z p.1} from fun z g =>
    (show (p.2:ℝ) < z p.1 from g).le) (isClosed_le continuous_const (continuous_apply _))) a

theorem shared_flat {A B : Surface} (a : Embedded A) (b : Embedded B)
    (sa : A.material = D.material ∩ half p false)
    (sb : B.material = D.material ∩ half p true)
    (l : f ∈ faceList A) (r : reverse f ∈ faceList B) : panel f ⊆ plane p := by
  intro x hx
  have y : x ∈ panel (reverse f) := (orient_panel f true).symm.subset hx
  exact le_antisymm (closed_side sa (panel_boundary a l hx))
    (closed_side sb (panel_boundary b r y))

theorem on_cut {x} (shape : V.material = D.material ∩ half p false)
    (z : x ∈ frontier V.material) (m : x ∈ D.material) : x ∈ plane p := by
  have a : x p.1 ≤ (p.2:ℝ) := closed_side shape z
  exact a.eq_or_lt.resolve_right fun h => z.2 (V.op.interior_eq.symm.subset
    (shape.symm.subset ⟨m,h⟩))

theorem flat_or_old (ev : Embedded V) (shape : V.material = D.material ∩ half p false)
    (m : f ∈ faceList V) : panel f ⊆ frontier D.material ∨
      panel f ⊆ plane p ∧ (panel f ∩ D.material).Nonempty := by
  by_cases has : (panel f ∩ D.material).Nonempty
  · obtain ⟨x,a,g⟩ := has
    have k : x p.1 = (p.2:ℝ) := on_cut shape (panel_boundary ev m a) g
    refine Or.inr ⟨?_,x,a,g⟩
    intro y hy
    let w := fun t : ℝ => (1-t) • x + t • y
    have hg : Continuous w := by unfold w; fun_prop
    obtain ⟨r,pos,rsub⟩ := Metric.isOpen_iff.mp (D.op.preimage hg) 0 (by simpa [w])
    let t := min r 1 / 2
    have dt : 0 < t := by unfold t; positivity
    have small : t < r := by unfold t; linarith [min_le_left r 1]
    have le : 0 ≤ 1-t := by unfold t; linarith [min_le_right r 1]
    have wm : w t ∈ D.material := rsub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos dt]; exact small)
    have pan : w t ∈ panel f := convex_convexHull ℝ (corners f) a hy le dt.le (by ring)
    have e : w t p.1 = (p.2:ℝ) := on_cut shape (panel_boundary ev m pan) wm
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,k] at e
    change y p.1 = (p.2:ℝ)
    apply mul_left_cancel₀ dt.ne'
    linarith
  left
  intro y hy
  exact ⟨closure_mono (shape.subset.trans inter_subset_left) (panel_boundary ev m hy).1,
    fun q => has ⟨_,hy,interior_subset q⟩⟩

end SmallCover.Draft.Clip.Position
