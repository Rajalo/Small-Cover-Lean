import SmallCover.Draft.SplitTriangles

/-! On a coplanar output triangle, the sign of the tetrahedral volume is forced by the orientation of the clipped surface. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Filter Topology
variable {D V : Surface} {p : Blade} {f : Facet} {u : Bool}

def height (p : Blade) (u : Bool) (x : Space) :=
  if u then x p.1 - (p.2:ℝ) else (p.2:ℝ) - x p.1
theorem height_iff (p : Blade) (u : Bool) (x : Space) :
    0 < height p u x ↔ x ∈ half p u := by
  cases u <;> simp [height,half]

theorem proportional (g : panel f ⊆ plane p) (u : Bool) (x y : Space) :
    height p u x * vol f.1 f.2.1 f.2.2 y = height p u y * vol f.1 f.2.1 f.2.2 x := by
  have h : corners f ⊆ plane p := (subset_convexHull ℝ _).trans g
  have a : f.1 p.1 = (p.2:ℝ) := h (by simp [corners] : f.1 ∈ corners f)
  have b : f.2.1 p.1 = (p.2:ℝ) := h (by simp [corners] : f.2.1 ∈ corners f)
  have c : f.2.2 p.1 = (p.2:ℝ) := h (by simp [corners] : f.2.2 ∈ corners f)
  rcases p with ⟨i,m⟩
  fin_cases i <;> cases u <;> simp [height,vol] at a b c ⊢ <;> rw [a,b,c] <;> ring

theorem direction_of_shape (ev : Embedded V) (shape : V.material = D.material ∩ half p u)
    (l : f ∈ faceList V) (g : panel f ⊆ plane p) (y : Space) :
    vol f.1 f.2.1 f.2.2 y < 0 ↔ y ∈ half p u := by
  obtain ⟨x,hx⟩ := (heart_dense f).1.nonempty
  have mem := (panel_boundary ev l (heart_inside _ hx)).1
  obtain ⟨a,b,c,ha,hb,hc,h,rfl⟩ := hx
  obtain ⟨S,r,op,m⟩ := mem_nhds_iff.mp (ev.outward f l a b c ha hb hc h)
  obtain ⟨z,k,t⟩ := mem_closure_iff.mp mem S op m
  have low := (r k).mp t
  have high := (height_iff p u z).mpr (shape.subset t).2
  rw [← height_iff]
  have h := proportional g u z y
  constructor
  · intro neg
    by_contra! bad
    linarith only [h,mul_neg_of_pos_of_neg high neg,mul_nonneg_of_nonpos_of_nonpos bad low.le]
  intro pos
  by_contra! bad
  linarith only [h,mul_neg_of_pos_of_neg pos low,mul_nonneg high.le bad]

end SmallCover.Draft.Clip.Position
