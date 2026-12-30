import SmallCover.Draft.FrameExample

/-! For a finite rectangle union whose opposite sides have distinct
coordinates, every interior point is interior to an individual rectangle.
The frontier may therefore be computed by removing interior overlaps. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


open Metric
variable {S : Set Rect} {p : Plane}

theorem offset_point (x : ℝ) (i : Bool) {r : ℝ} (hr : 0 < r) :
    ∃ t, dist t x < r ∧ ¬halfAxis i x t := by
  cases i
  · refine ⟨x+r/2,?_,?_⟩
    · rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    · simp only [halfAxis,Bool.false_eq_true,if_false,not_le]; linarith
  · refine ⟨x-r/2,?_,?_⟩
    · rw [Real.dist_eq,abs_lt]; constructor <;> linarith
    · simp only [halfAxis,if_true,not_le]; linarith

theorem inner_member (fin : S.Finite) (pos : positive S) (sep : noOpposite S)
    (h : p ∈ interior (material S)) : ∃ e ∈ S, p ∈ interior (box e) := by
  obtain ⟨i,j,t⟩ := neighborhood_shape fin pos sep p
  have localHit : ∀ᶠ q in 𝓝 p, localUnion S p (halfAxis i p.1 q.1) (halfAxis j p.2 q.2) :=
    (t.and (mem_interior_iff_mem_nhds.mp h : ∀ᶠ q in 𝓝 p, q ∈ material S)).mono
      (fun _ v => v.1.mp v.2)
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp localHit
  obtain ⟨x,hx,ex⟩ := offset_point p.1 i hr
  obtain ⟨y,hy,ey⟩ := offset_point p.2 j hr
  have close : (x,y) ∈ ball p r := by
    rw [mem_ball,Prod.dist_eq]
    exact max_lt hx hy
  obtain ⟨e,g,_,a,b⟩ := sub close
  refine ⟨e,g,?_⟩
  rw [box,interior_prod_eq,interior_Icc,interior_Icc]
  exact ⟨a.resolve_right ex,b.resolve_right ey⟩

theorem no_seam {e f : Rect}
    (fin : (S ∪ {e} ∪ {f}).Finite) (pos : positive (S ∪ {e} ∪ {f}))
    (sep : noOpposite (S ∪ {e} ∪ {f})) :
    interior (material S ∪ box e ∪ box f) =
      interior (material S) ∪ interior (box e) ∪ interior (box f) := by
  apply Subset.antisymm
  · intro x hx
    have eq : material (S ∪ {e} ∪ {f}) = material S ∪ box e ∪ box f := by
      rw [material_union,material_union,one_face,one_face]
    rw [← eq] at hx
    obtain ⟨t,ht,h⟩ := inner_member fin pos sep hx
    simp only [mem_union,mem_singleton_iff] at ht
    rcases ht with (g|rfl)|rfl
    · exact .inl (.inl (interior_mono (fun _ u => mem_iUnion₂.mpr ⟨t,g,u⟩) h))
    · exact .inl (.inr h)
    · exact .inr h
  · exact union_subset (union_subset (interior_mono (subset_union_left.trans subset_union_left))
      (interior_mono (subset_union_right.trans subset_union_left))) (interior_mono subset_union_right)

end SmallCover.Draft.Mesh.Bars
