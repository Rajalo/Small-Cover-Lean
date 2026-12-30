import SmallCover.Draft.CapOpen

/-! The union of the closed coplanar triangles is the closure of the open section for either nontrivial half. For arbitrary cuts, including a repeated plane, the coplanar triangles cover the open section. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
variable {D V : Surface} {x : Space} {p : Blade} {f : Facet} {u : Bool}

def level (p : Blade) (f : Facet) := f.1 ∈ plane p ∧ f.2.1 ∈ plane p ∧ f.2.2 ∈ plane p
def flats (V : Surface) (p : Blade) := (faceList V).toFinset.filter (level p)
def unionPanels (A : Finset Facet) := ⋃ f ∈ A, panel f

theorem level_iff : level p f ↔ panel f ⊆ plane p := by
  have a : Convex ℝ (plane p) := by
    intro x hx y hy s t _ _ eq
    change x p.1 = (p.2:ℝ) at hx
    change y p.1 = (p.2:ℝ) at hy
    change _ = (p.2:ℝ)
    rw [Pi.add_apply,Pi.smul_apply,Pi.smul_apply,hx,hy,← add_smul,eq,one_smul]
  have g : level p f ↔ corners f ⊆ plane p := by simp [level,corners,insert_subset_iff]
  exact g.trans ⟨fun h => convexHull_min h a, fun h => (subset_convexHull ℝ _).trans h⟩

theorem flat_iff : f ∈ flats V p ↔ f ∈ faceList V ∧ panel f ⊆ plane p := by
  simp [flats,level_iff]
theorem faces_closed (A : Finset Facet) : IsClosed (unionPanels A) :=
  isClosed_biUnion_finset fun f _ =>
    (show (corners f).Finite from by simp [corners]).isCompact_convexHull.isClosed

theorem in_section (ev : Embedded V) (shape : V.material = D.material ∩ half p u) :
    D.material ∩ plane p ⊆ unionPanels (flats V p) := by
  rintro x ⟨m,g⟩
  have a : x ∈ frontier V.material := by
    rw [V.op.frontier_eq,shape]
    refine ⟨D.op.inter_closure ⟨m,plane_closure g u⟩,fun h => ?_⟩
    have k : x p.1 = (p.2:ℝ) := g
    have d := h.2
    cases u <;> simp [half,k] at d
  rw [← V.walls] at a
  obtain ⟨s,t⟩ := mem_iUnion.mp a
  rw [ev.mesh s] at t
  obtain ⟨f,l,hx⟩ := mem_iUnion₂.mp t
  have l' := Marked.listed l
  refine mem_iUnion₂.mpr ⟨f,flat_iff.mpr ⟨l',?_⟩,hx⟩
  intro y hy
  let w := fun t : ℝ => (1-t) • x + t • y
  have hg : Continuous w := by unfold w; fun_prop
  obtain ⟨r,pos,sub⟩ := Metric.isOpen_iff.mp (D.op.preimage hg) 0 (by simpa [w])
  let t := min r 1 / 2
  have dt : 0 < t := by unfold t; positivity
  have small : t < r := by unfold t; linarith [min_le_left r 1]
  have le : 0 ≤ 1-t := by unfold t; linarith [min_le_right r 1]
  have wm : w t ∈ D.material := sub (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos dt]; exact small)
  have z := panel_boundary ev l' (convex_convexHull ℝ (corners f) hx hy le dt.le (by ring))
  have e : w t p.1 = (p.2:ℝ) := by
    have side := closed_side shape z
    have no : w t ∉ half p u := fun qu => z.2 (V.op.interior_eq.symm.subset (shape.symm.subset ⟨wm,qu⟩))
    cases u <;> simp [half,w] at side no ⊢ <;> linarith
  have k : x p.1 = (p.2:ℝ) := g
  simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,k] at e
  change y p.1 = (p.2:ℝ)
  apply mul_left_cancel₀ dt.ne'
  linarith

theorem closed_section (e : Embedded D) (a : acrossPlane D p)
    (ev : Embedded V) (shape : V.material = D.material ∩ half p u) :
    unionPanels (flats V p) = closure (D.material ∩ plane p) := by
  refine Subset.antisymm (iUnion₂_subset fun f m => ?_)
    (closure_minimal (in_section ev shape) (faces_closed _))
  obtain ⟨l,g⟩ := flat_iff.mp m
  exact (heart_dense f).2.trans (closure_mono
    (subset_inter (cap_open e a ev shape l g) ((heart_inside _).trans g)))

end SmallCover.Draft.Clip.Position
