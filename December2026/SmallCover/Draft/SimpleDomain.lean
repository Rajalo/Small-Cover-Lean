import SmallCover.Draft.BarSamples
import SmallCover.Draft.Diameter

/-! A simple domain is a rational orthogonal polygon with connected
frontier. The polygon predicate includes connected interior and the
local manifold charts at every boundary point. Connectedness is the
single-component criterion on that finite polygonal boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


def simple (P : Set Plane) := polygon P ∧ IsConnected (frontier P)

variable {P : Set Plane} {S : Set Rect} {F : Set Bar} {D : Set Addr} {w : ℤ}

theorem scale_rim (hw : 0 < w) (h : IsConnected (frontier P)) :
    IsConnected (frontier (unitImage w P)) := by
  have pos : 0 < (w:ℝ)⁻¹ := by positivity
  change IsConnected (frontier (dilation pos '' P))
  rw [← (dilation pos).image_frontier]
  exact (dilation pos).isConnected_image.mpr h

theorem single_cycle (sp : Split F) (tree : Tree F D) (hw : 0 < w) :
    simple (unitImage w (material (layout F D))) := by
  obtain ⟨f,p,g⟩ := layout_valid sp.toValid tree.fin
  exact ⟨normalized_rectangles hw f p g tree.good,scale_rim hw tree.rim⟩

theorem eighth_scale (a : ℤ) (P : Set Plane) :
    unitImage (8*a) P = unitImage a (unitImage 8 P) := by
  unfold unitImage stretch
  rw [image_image]
  apply congrArg (fun f : Plane → Plane => f '' P)
  funext p
  simp only [Function.comp_apply,Int.cast_mul,mul_inv_rev,← mul_assoc]

theorem all_budgets (hw : 0 < w) (sp : Split F) (tree : Tree F D)
    (eq : unionOf F = P) :
    let Q := unitImage (8*w) (material (layout F D))
    simple Q ∧ Q ⊆ unitImage w P ∧
      ∀ k, (HasBoxes 1 Q k ↔ HasBoxes 1 (unitImage w P) k) ∧
        (discoCover 1 Q k ↔ HasBoxes 1 (unitImage w P) k) ∧
        (discoPartition 1 Q k ↔ HasBoxes 1 (unitImage w P) k) := by
  have hp := single_cycle sp tree (show 0 < 8*w by omega)
  let Q := unitImage (8*w) (material (layout F D))
  have e : Q = unitImage w (region F D) := eighth_scale w _
  refine ⟨hp,?_,?_⟩
  · change Q ⊆ _
    rw [e,← eq]
    exact image_mono (stays_in tree.links)
  intro k
  have b : HasBoxes 1 Q k ↔ HasBoxes 1 (unitImage w P) k := by
    rw [e,normalized_boxes hw,normalized_boxes hw,← eq]
    exact bar_restore tree.links _ _
  have m := disco_equivalence (by norm_num : (0:ℝ) < 1) hp.1.parts k
  exact ⟨b,m.2.trans b,m.1.trans b⟩

theorem simplify_polygon (fin : S.Finite) (pos : positive S) (sep : noOpposite S)
    (con : IsConnected (material S)) (hw : 0 < w) :
    ∃ T : Set Rect, T.Finite ∧ T.ncard ≤ 2*(raw S).ncard ∧
      simple (unitImage (8*w) (material T)) ∧
      unitImage (8*w) (material T) ⊆ unitImage w (material S) ∧
      ∀ k, HasBoxes 1 (unitImage (8*w) (material T)) k ↔
        HasBoxes 1 (unitImage w (material S)) k := by
  obtain ⟨V,h,eq,sz⟩ := bars_exist fin pos sep
  obtain ⟨E,tree⟩ := spanning h (eq.symm ▸ con)
  obtain ⟨a,b,c⟩ := all_budgets hw h tree eq
  refine ⟨layout V E,(layout_valid h.toValid tree.fin).1,?_,a,b,fun k => (c k).1⟩
  have count := tree.count
  have u := ncard_union_le (rib '' V) (link '' E)
  have x := ncard_image_le (f:=rib) h.fin
  have y := ncard_image_le (f:=link) tree.fin
  unfold layout
  omega

end SmallCover.Draft.Mesh.Bars
