import SmallCover.Draft.OverlayBoundary

/-! Convert the boundary list into the exact product-coordinate triangulation convention used for the input to the occupied-cell scan. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Events Grid
def charts : Space ≃ₜ Point3 where
  toFun := vectorPoint
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  continuous_toFun := by unfold vectorPoint; fun_prop
  continuous_invFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    exact continuous_snd.comp continuous_snd

theorem mesh_export {L : List Triple} {P : Set Space} (h : Complex3.MeshOf L P) :
    Triangulated L.get (charts '' P) := by
  constructor
  · rw [← charts.image_interior,← charts.image_closure,h.regular]
  · exact fun i => h.proper _ (List.get_mem _ i)
  intro x
  obtain ⟨y,rfl⟩ := charts.surjective x
  rw [← charts.image_frontier,charts.injective.mem_set_image,h.front]
  constructor
  · rintro ⟨p,m,hx⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
    exact ⟨i,hx⟩
  rintro ⟨i,e⟩
  exact ⟨_,List.get_mem _ i,e⟩

end SmallCover.Draft.Stars
