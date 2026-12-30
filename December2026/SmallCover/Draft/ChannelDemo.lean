import SmallCover.Draft.ChannelCorrect
import SmallCover.Draft.BarExample

/-! A checked nonempty instance of the marked-input theorem.
The single hole is (2,8) × (1,4) in fifths. Its marked unit interval
starts at (2,4). -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Demo

def outerBox := plate 0 10 0 5
def innerBox := plate 2 8 1 4
def cutArc := (vert 2 1 4 ∪ horiz 2 8 1 ∪ vert 8 1 4) ∪ horiz 3 8 4
def rims : Option (Fin 1) → Set Plane
  | none => frontier outerBox
  | some _ => frontier innerBox

theorem inset : innerBox ⊆ interior outerBox := by
  intro p hp
  rw [outerBox,plate_open]
  rw [innerBox,plate_mem] at hp
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem frame_eq : material (entries ringDemo.faces) = outerBox ∩ (interior innerBox)ᶜ := by
  rw [ring_entries]
  ext p
  simp only [Bars.four,material_union,one_face,mem_union,box,mem_prod,mem_Icc,
    mem_inter_iff,mem_compl_iff,outerBox,innerBox,plate_mem,plate_open]
  push_cast
  constructor
  · rintro (((g|g)|g)|g)
    all_goals
      refine ⟨⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩,?_⟩
      intro h
      linarith
  rintro ⟨⟨x,y⟩,no⟩
  rcases le_or_gt p.2 1 with w|w
  · exact .inl (.inl (.inl ⟨x,y.1,w⟩))
  rcases le_or_gt p.1 2 with u|u
  · exact .inl (.inl (.inr ⟨⟨x.1,u⟩,y⟩))
  rcases le_or_gt 4 p.2 with v|v
  · exact .inl (.inr ⟨x,v,y.2⟩)
  exact .inr ⟨⟨le_of_not_gt (fun q => no ⟨⟨u,q⟩,w,v⟩),x.2⟩,y⟩

theorem inner_regular : closure (interior innerBox) = innerBox := by
  rw [innerBox,plate,interior_prod_eq,interior_Icc,interior_Icc,
    rectangle_closure (by norm_num) (by norm_num)]

theorem surface_eq : frontier (material (entries ringDemo.faces)) = ⋃ j, rims j := by
  have e : (⋃ j, rims j) = frontier outerBox ∪ frontier innerBox := by
    ext p
    constructor
    · intro h
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      cases j
      · exact .inl hj
      exact .inr hj
    rintro (h|h)
    · exact mem_iUnion.mpr ⟨none,h⟩
    exact mem_iUnion.mpr ⟨some 0,h⟩
  have cl : IsClosed outerBox := plate_closed
  have ch : IsClosed innerBox := plate_closed
  rw [frame_eq,e,frontier,(cl.inter isOpen_interior.isClosed_compl).closure_eq,
    interior_inter,interior_compl,inner_regular]
  ext p
  have a : p ∈ interior innerBox → p ∈ innerBox := fun h => interior_subset h
  have b : p ∈ innerBox → p ∈ interior outerBox := fun h => inset h
  have c : p ∈ interior outerBox → p ∈ outerBox := fun h => interior_subset h
  simp only [frontier,cl.closure_eq,ch.closure_eq,mem_diff,mem_inter_iff,mem_compl_iff,mem_union]
  tauto

theorem around : IsConnected cutArc := by
  have c : IsConnected (vert 2 1 4 ∪ horiz 2 8 1) :=
    IsConnected.union ⟨(2,1),by norm_num [vert],by norm_num [horiz]⟩
      (vert_conn _ (by norm_num)) (horiz_conn (by norm_num) _)
  have d : IsConnected (vert 2 1 4 ∪ horiz 2 8 1 ∪ vert 8 1 4) :=
    IsConnected.union ⟨(8,1),.inr (by norm_num [horiz]),by norm_num [vert]⟩ c (vert_conn _ (by norm_num))
  exact IsConnected.union ⟨(8,4),.inr (by norm_num [vert]),by norm_num [horiz]⟩ d
    (horiz_conn (by norm_num) _)

theorem whole_rim : frontier innerBox = cutArc ∪ horiz 2 3 4 := by
  ext p
  rw [innerBox,on_rim]
  simp only [cutArc,horiz,vert,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
  constructor
  · rintro ⟨x,y,h|h|h|h⟩
    · exact .inl (.inl (.inl (.inl ⟨h,y⟩)))
    · exact .inl (.inl (.inr ⟨h,y⟩))
    · exact .inl (.inl (.inl (.inr ⟨x,h⟩)))
    rcases le_total p.1 3 with a|a
    · exact .inr ⟨⟨x.1,a⟩,h⟩
    exact .inl (.inr ⟨⟨a,x.2⟩,h⟩)
  rintro ((((⟨h,y⟩|⟨x,h⟩)|⟨h,y⟩)|⟨x,h⟩)|⟨x,h⟩)
  · exact ⟨by rw [h]; norm_num,y,.inl h⟩
  · exact ⟨x,by rw [h]; norm_num,.inr (.inr (.inl h))⟩
  · exact ⟨by rw [h]; norm_num,y,.inr (.inl h)⟩
  all_goals exact ⟨⟨by linarith,by linarith⟩,by rw [h]; norm_num,.inr (.inr (.inr h))⟩

end Demo

end SmallCover.Draft.Mesh.Surgery

