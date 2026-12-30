import SmallCover.Draft.ChannelDemo

/-! The sample frame is a valid marked domain. Its executable cut
has connected frontier and disconnected partition optimum two. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Demo

def startX : Fin 1 → ℤ := fun _ => 2
def startY : Fin 1 → ℤ := fun _ => 4
def demoCut := openHoles ringDemo startX startY

theorem different : Disjoint (frontier outerBox) (frontier innerBox) := by
  have cl : IsClosed innerBox := plate_closed
  exact disjoint_left.mpr fun _ h g => h.2 (inset (cl.closure_eq.subset g.1))

def data : Marked ringDemo.faces startX startY where
  pos := ring_suitable.pos
  orth := polygon_charts (List.finite_toSet _) ring_suitable.pos ring_suitable.sep
  C := rims
  surface := surface_eq
  outside := complete_rim (by norm_num) (by norm_num)
  separate := by
    rintro (_|i) (_|j) h
    · exact False.elim (h rfl)
    · exact different
    · exact different.symm
    exact False.elim (h (congrArg some (Subsingleton.elim i j)))
  H := fun _ => interior innerBox
  holes := by
    intro _
    rw [frame_eq]
    exact disjoint_left.mpr fun _ h g => g.2 h
  bounded := by
    intro _
    rw [inner_regular]
    exact isCompact_Icc.prod isCompact_Icc
  edges := by
    intro _
    change frontier (interior innerBox) = frontier innerBox
    have cl : IsClosed innerBox := plate_closed
    rw [frontier,inner_regular,interior_interior,frontier,cl.closure_eq]
  highest := by
    intro i p h
    change p ∈ frontier (plate 2 8 1 4) at h
    simpa [startY] using (on_rim.mp h).2.1.2
  rest := fun _ => cutArc
  arc := fun _ => around
  west := fun _ => .inl (.inl (.inl (by norm_num [startX,startY,vert])))
  east := fun _ => .inr (by norm_num [startX,startY,horiz])
  clear := by
    intro _ x a b
    simp only [cutArc,horiz,vert,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
    norm_num [startX,startY] at a b ⊢
    exact ⟨⟨by linarith,by linarith⟩,by intro h; linarith⟩
  whole := by
    intro i
    norm_num [rims,startX,startY]
    exact whole_rim

theorem demo_optimum : simple demoCut.region ∧ discoPartition 1 demoCut.region 2 ∧
    ∀ K, HasBoxes 1 demoCut.region K → 2 ≤ K := by
  obtain ⟨_,_,_,_,s,_,_,_,_,all⟩ := open_correct (d:=ringDemo) data (by decide)
  refine ⟨s,?_,fun k h => ring_boxes.2 k ((all k).1.mp h)⟩
  apply (all 2).2.2.mpr
  exact (disco_equivalence zero_lt_one
    ((material_parts (List.finite_toSet ringDemo.faces) ring_suitable.pos).stretching
      (by norm_num [ringDemo] : (0:ℝ) < (ringDemo.denominator:ℝ)⁻¹)) 2).1.mpr ring_boxes.1

end Demo

end SmallCover.Draft.Mesh.Surgery


