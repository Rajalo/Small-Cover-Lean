import SmallCover.Draft.Orthogonal

/-! Uniform scaling of planar domains, jobs, and budgets. A common
integer denominator and an explicit finite rectangular representation
certify rational polyhedrality. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Topology Filter
variable {P : Set Plane} {c : ℝ} {K : ℕ} {D : ℤ}

def dilation (h : 0 < c) : Plane ≃ₜ Plane where
  toFun z := (c*z.1,c*z.2)
  invFun z := (z.1/c,z.2/c)
  left_inv z := by simp [mul_div_cancel_left₀ _ h.ne']
  right_inv z := by simp [mul_div_cancel₀ _ h.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem regular_scale (hc : 0 < c) (h : regularJob P) : regularJob (stretch c P) := by
  change regularJob (dilation hc '' P)
  unfold regularJob
  rw [← (dilation hc).image_interior,← (dilation hc).image_closure,h.2]
  exact ⟨(dilation hc).isConnected_image.mpr h.1,rfl⟩

theorem axis_scale (hc : 0 < c) (d : Bool) (x y : ℝ) :
    halfAxis d (c*x) (c*y) ↔ halfAxis d x y := by
  cases d <;> simp only [halfAxis,Bool.false_eq_true,if_false,if_true] <;>
    exact ⟨fun h => le_of_mul_le_mul_left h hc,fun h => mul_le_mul_of_nonneg_left h hc.le⟩

theorem orthogonal_scale (hc : 0 < c) (h : orthogonal P) : orthogonal (stretch c P) := by
  intro p hp
  let e := dilation hc
  change p ∈ frontier (e '' P) at hp
  rw [← e.image_frontier] at hp
  obtain ⟨z,hz,rfl⟩ := hp
  obtain ⟨i,j,s,g⟩ := h z hz
  refine ⟨i,j,s,?_⟩
  have t : Tendsto e.symm (𝓝 (e z)) (𝓝 z) := by
    simpa using e.symm.continuous.tendsto (e z)
  filter_upwards [t.eventually g] with q hq
  obtain ⟨w,rfl⟩ := e.surjective q
  rw [e.symm_apply_apply] at hq
  change e w ∈ e '' P ↔ s.holds (halfAxis i (c*z.1) (c*w.1)) (halfAxis j (c*z.2) (c*w.2))
  rw [axis_scale hc,axis_scale hc,← hq]
  refine ⟨?_,mem_image_of_mem _⟩
  rintro ⟨u,hu,hw⟩
  exact e.injective hw ▸ hu

theorem box_scale (hc : 0 < c) {d : ℝ} {u z : Plane} (h : Sq d u z) :
    Sq (c*d) (dilation hc u) (dilation hc z) := by
  dsimp only [Sq,dilation]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc.le,by simpa only [mul_add] using mul_le_mul_of_nonneg_left h.2.1 hc.le,
    mul_le_mul_of_nonneg_left h.2.2.1 hc.le,by simpa only [mul_add] using mul_le_mul_of_nonneg_left h.2.2.2 hc.le⟩

def unitImage (D : ℤ) (P : Set Plane) := stretch (D:ℝ)⁻¹ P

def rationalRectangles (P : Set Plane) :=
  ∃ (D : ℤ) (S : Set Rect), 0 < D ∧ S.Finite ∧ positive S ∧ P = unitImage D (material S)

def polygon (P : Set Plane) :=
  IsCompact P ∧ regularJob P ∧ rationalRectangles P ∧ orthogonal P

def unitCover (P : Set Plane) (K : ℕ) :=
  ∃ f : Fin K → Set Plane, (⋃ i, f i) = P ∧
    ∀ i, polygon (f i) ∧ ∃ u, ∀ z ∈ f i, Sq 1 u z

theorem normalized_rectangles {S : Set Rect} (hd : 0 < D)
    (fin : S.Finite) (pos : positive S) (sep : noOpposite S)
    (reg : regularJob (material S)) : polygon (unitImage D (material S)) := by
  have hc : 0 < (D:ℝ)⁻¹ := by positivity
  exact ⟨(compact_material fin).image (dilation hc).continuous,
    regular_scale hc reg,⟨D,S,hd,fin,pos,rfl⟩,orthogonal_scale hc (polygon_charts fin pos sep)⟩

theorem normalized_mesh {S : Set Rect} (hd : 0 < D) (hk : 0 < K) (h : solid S) :
    polygon (unitImage D (scaled K (material S))) := by
  have reg : regularJob (scaled K (material S)) :=
    ⟨connected_interior hk h.2.2,(thick_properties hk h.1 h.2.1).1⟩
  rw [scaled_rectangles hk h.2.1] at reg ⊢
  exact normalized_rectangles hd (h.1.image _) (positive_thick K h.2.1) (thick_separated S K) reg

theorem normalize_plan (hk : 0 < K) (hd : 0 < side D K) (plan : meshPlan D P K) :
    unitCover (unitImage (side D K) (scaled K P)) K := by
  obtain ⟨f,rfl,h⟩ := plan
  let d := side D K
  have hc : 0 < (d:ℝ)⁻¹ := by unfold d; positivity
  refine ⟨fun i => unitImage d (scaled K (material (f i))),?_,?_⟩
  · rw [scaled_union hk]
    simp only [unitImage,stretch,image_iUnion,d]
  intro i
  obtain ⟨fin,ord,conn,u,hu⟩ := h i
  obtain ⟨w,hw⟩ := scaled_fit hk hu
  refine ⟨normalized_mesh hd hk ⟨fin,ord,conn⟩,dilation hc w,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have H := box_scale hc (hw z hz)
  have eq : (d:ℝ)⁻¹ * (side D K:ℝ) = 1 := inv_mul_cancel₀ (by positivity : (side D K:ℝ) ≠ 0)
  rw [eq] at H
  exact H

theorem normalized_boxes (hd : 0 < D) :
    HasBoxes 1 (unitImage D P) K ↔ HasBoxes D P K := by
  have h := stretch_iff P (by positivity : 0 < (D:ℝ)⁻¹) (D:ℝ) K
  rw [inv_mul_cancel₀ (by positivity)] at h
  exact h

theorem unitCover.boxes (h : unitCover P K) : HasBoxes 1 P K := by
  obtain ⟨f,e,hf⟩ := h
  exact jobs_boxes ⟨f,e,fun i => ⟨(hf i).1.2.1,(hf i).2⟩⟩

theorem add_boxes {d : ℝ} {L : ℕ} (le : L ≤ K) (h : HasBoxes d P L) : HasBoxes d P K := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => if g : i.val < L then u ⟨i.val,g⟩ else (0,0),?_⟩
  intro z hz
  obtain ⟨i,g⟩ := hu z hz
  refine ⟨⟨i.val,i.isLt.trans_le le⟩,?_⟩
  simpa only [dif_pos i.isLt] using g

end SmallCover.Draft.Mesh
