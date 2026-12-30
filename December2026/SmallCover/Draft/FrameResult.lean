import SmallCover.Draft.FrameLower
import SmallCover.Draft.FrameCovers

/-! The connectivity obstruction of Section 6. In both the lower
bounds, arbitrary real placements and arbitrary regular connected pieces
are allowed. The upper bounds give rational polygonal jobs. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

namespace Frame


def intact := unitImage 160 before
def opened := cut intact (unitImage 160 trench)

theorem opening_subset : opened ⊆ intact := by
  have eq := uncut_polygon.2.1.2
  exact (closure_mono inter_subset_left).trans eq.subset

theorem after_two_boxes : HasBoxes 1 opened 2 := by
  obtain ⟨u,h⟩ := before_two.boxes
  exact ⟨u,fun x hx => h x (opening_subset hx)⟩

theorem intact_lower {K : ℕ} (h : HasBoxes 1 intact K) : 2 ≤ K := by
  obtain ⟨u,h⟩ := h
  refine two_required ⟨u,fun x hx => h x (opening_subset ?_)⟩
  rwa [opened,intact,physical_cut]

theorem frame_obstruction :
    polygon intact ∧ polygon opened ∧
    unitCover intact 2 ∧ (∀ K, HasBoxes 1 intact K → 2 ≤ K) ∧
    unitCover opened 3 ∧ (∀ K, jobs 1 opened K → 3 ≤ K) ∧
    discoPartition 1 opened 2 ∧ (∀ K, HasBoxes 1 opened K → 2 ≤ K) := by
  have eq : opened = unitImage 160 after := physical_cut
  have o : polygon opened := eq.symm ▸ cut_polygon
  refine ⟨uncut_polygon,o,before_two,fun _ => intact_lower,eq.symm ▸ after_three,?_,
    allocate_boxes (by norm_num) o.parts after_two_boxes,?_⟩
  · rw [eq]; exact fun _ => three_required
  · rw [eq]; exact fun _ => two_required

end Frame
end SmallCover.Draft.Mesh
