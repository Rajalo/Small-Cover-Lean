import SmallCover.Draft.ExampleCut

/-! Rational polygon certificates and explicit connected covers of the
uncut and cut frames in the original unit scale. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

namespace Frame


theorem uncut_polygon : polygon (unitImage 160 before) := by
  let S : Set Rect := {((0,0),(320,48))} ∪ {((0,0),(64,160))} ∪ {((256,0),(320,160))} ∪ {((0,112),(320,160))}
  have eq : material S = before := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact before_regular

theorem cut_polygon : polygon (unitImage 160 after) := by
  let S : Set Rect := {((0,0),(320,48))} ∪ {((0,0),(64,160))} ∪ {((256,0),(320,160))} ∪ {((0,112),(67,160))} ∪ {((69,112),(320,160))}
  have eq : material S = after := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact after_regular

theorem west_polygon : polygon (unitImage 160 (wing 160)) := by
  let S : Set Rect := {((0,0),(160,48))} ∪ {((0,0),(64,160))} ∪ {((0,112),(160,160))}
  have eq : material S = (wing 160) := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact wing_regular (by decide)

theorem short_polygon : polygon (unitImage 160 (wing 67)) := by
  let S : Set Rect := {((0,0),(160,48))} ∪ {((0,0),(64,160))} ∪ {((0,112),(67,160))}
  have eq : material S = (wing 67) := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact wing_regular (by decide)

theorem east_polygon : polygon (unitImage 160 east) := by
  let S : Set Rect := {((160,0),(320,48))} ∪ {((256,0),(320,160))} ∪ {((160,112),(320,160))}
  have eq : material S = east := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · apply Set.Finite.union _ (finite_singleton _)
    apply Set.Finite.union _ (finite_singleton _)
    exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact east_regular

theorem loose_polygon : polygon (unitImage 160 loose) := by
  let S : Set Rect := {((69,112),(160,160))}
  have eq : material S = loose := by simp only [S,material_union,one_face]; rfl
  rw [← eq]
  apply normalized_rectangles (by decide)
  · exact finite_singleton _
  · norm_num [positive,S]
  · norm_num [noOpposite,S]
  · rw [eq]; exact bar_regular (by decide) (by decide)

def good (P : Set Plane) := polygon P ∧ ∃ u, ∀ z ∈ P, Sq 1 u z

theorem fits {P : Set Plane} (a : ℝ) (h : polygon (unitImage 160 P))
    (g : ∀ z ∈ P, Sq 160 (a,0) z) : good (unitImage 160 P) := by
  have pos : (0:ℝ) < (↑(160:ℤ):ℝ)⁻¹ := by norm_num
  refine ⟨h,dilation pos (a,0),?_⟩
  rintro _ ⟨p,hp,rfl⟩
  have w := box_scale pos (g p hp)
  rw [show (↑(160:ℤ):ℝ)⁻¹ * 160 = 1 by norm_num] at w
  exact w

theorem west_good {w : ℤ} (hw : w ≤ 160) (poly : polygon (unitImage 160 (wing w))) :
    good (unitImage 160 (wing w)) := by
  apply fits 0 poly
  intro p hp
  have b := Int.cast_le (R:=ℝ) |>.mpr hw
  simp only [wing,postL,roof,mem_union,mem_bar,Sq] at hp ⊢
  push_cast at hp b
  rcases hp with (u|u)|u <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem east_good : good (unitImage 160 east) := by
  apply fits 160 east_polygon
  intro p hp
  simp only [east,postR,roof,mem_union,mem_bar,Sq] at hp ⊢
  push_cast at hp
  rcases hp with (u|u)|u <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem loose_good : good (unitImage 160 loose) := by
  apply fits 0 loose_polygon
  intro p hp
  simp only [loose,roof,mem_bar,Sq] at hp ⊢
  push_cast at hp
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem before_two : unitCover (unitImage 160 before) 2 := by
  refine ⟨![unitImage 160 (wing 160),unitImage 160 east],?_,?_⟩
  · rw [before_union]
    ext p
    simp [mem_iUnion,Fin.exists_fin_succ,unitImage,stretch,image_union]
  · intro i
    fin_cases i
    · exact west_good (by decide) west_polygon
    · exact east_good

theorem after_three : unitCover (unitImage 160 after) 3 := by
  refine ⟨![unitImage 160 (wing 67),unitImage 160 east,unitImage 160 loose],?_,?_⟩
  · rw [after_union]
    ext p
    simp [mem_iUnion,Fin.exists_fin_succ,unitImage,stretch,image_union,or_assoc]
  · intro i
    fin_cases i
    · exact west_good (by decide) short_polygon
    · exact east_good
    · exact loose_good

end Frame
end SmallCover.Draft.Mesh
