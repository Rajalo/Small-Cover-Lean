import SmallCover.GridLocalization
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Connected.LocallyConnected

/-! The open and closed box conventions from the overview agree after
completion. The open ambient material is essential in the ball argument. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem completion_at_interior {U B : Set X} (hu : IsOpen U) (hb : Convex ℝ B)
    {x : X} (hx : x ∈ U ∩ B) :
    closure (connectedComponentIn (U ∩ closure B) x) =
      closure (connectedComponentIn (U ∩ B) x) := by
  let S := U ∩ closure B
  let C := connectedComponentIn (U ∩ B) x
  let D := connectedComponentIn S x
  let F := closure C
  let V := interior (F ∪ Sᶜ)
  have xs : x ∈ S := ⟨hx.1,subset_closure hx.2⟩
  have xd : x ∈ D := mem_connectedComponentIn xs
  have xf : x ∈ F := subset_closure (mem_connectedComponentIn hx)
  have openRel {y : X} (ys : y ∈ S) (yf : y ∈ F) : y ∈ V := by
    obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu y ys.1
    obtain ⟨z,hz,hc⟩ := mem_closure_iff.mp yf (Metric.ball y r)
      Metric.isOpen_ball (Metric.mem_ball_self hr)
    have hzB := (connectedComponentIn_subset _ _ hc).2
    have inc : Metric.ball y r ∩ B ⊆ C := by
      unfold C
      rw [connectedComponentIn_eq hc]
      exact ((convex_ball y r).inter hb).isPreconnected.subset_connectedComponentIn
        ⟨hz,hzB⟩ (fun _ h => ⟨sub h.1,h.2⟩)
    refine mem_interior.mpr ⟨Metric.ball y r,?_,Metric.isOpen_ball,Metric.mem_ball_self hr⟩
    intro w hw
    by_cases h : w ∈ S
    · exact Or.inl (closure_mono inc (Metric.isOpen_ball.inter_closure ⟨hw,h.2⟩))
    exact Or.inr h
  have sd : D ⊆ S := connectedComponentIn_subset _ _
  have inside : D ⊆ F := by
    intro y yd
    by_contra hn
    have cov : D ⊆ V ∪ Fᶜ := by
      intro v hv
      by_cases h : v ∈ F
      · exact Or.inl (openRel (sd hv) h)
      exact Or.inr h
    have hcon : IsPreconnected D := isPreconnected_connectedComponentIn
    obtain ⟨w,wd,wv,wf⟩ := hcon V (Fᶜ) isOpen_interior
      isClosed_closure.isOpen_compl cov ⟨x,xd,openRel xs xf⟩ ⟨y,yd,hn⟩
    exact (show w ∉ F from wf) ((interior_subset wv).resolve_right
      (fun h => h (sd wd)))
  exact Set.Subset.antisymm (closure_minimal inside isClosed_closure)
    (closure_mono (connectedComponentIn_mono _ (fun _ h => ⟨h.1,subset_closure h.2⟩)))

theorem move_base {U B : Set X} (hu : IsOpen U) (hb : Convex ℝ B)
    {x : X} (hx : x ∈ U ∩ closure B) :
    ∃ y ∈ U ∩ B, closure (connectedComponentIn (U ∩ closure B) x) =
      closure (connectedComponentIn (U ∩ B) y) := by
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu x hx.1
  obtain ⟨y,hy,hyb⟩ := mem_closure_iff.mp hx.2 (Metric.ball x r)
    Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hc : y ∈ connectedComponentIn (U ∩ closure B) x :=
    ((convex_ball x r).inter hb.closure).isPreconnected.subset_connectedComponentIn (F := U ∩ closure B)
      ⟨Metric.mem_ball_self hr,hx.2⟩ (fun _ h => ⟨sub h.1,h.2⟩) ⟨hy,subset_closure hyb⟩
  refine ⟨y,⟨sub hy,hyb⟩,?_⟩
  rw [connectedComponentIn_eq hc,completion_at_interior hu hb ⟨sub hy,hyb⟩]

theorem cube_facts (a : Point3) :
    Convex ℝ (interior (unitCube a)) ∧ closure (interior (unitCube a)) = unitCube a := by
  have he : unitCube a = Set.Icc a.1 (a.1+1) ×ˢ
      (Set.Icc a.2.1 (a.2.1+1) ×ˢ Set.Icc a.2.2 (a.2.2+1)) := by
    ext p
    simp only [unitCube,Set.mem_setOf_eq,Set.mem_prod,Set.mem_Icc,and_assoc]
  rw [he,interior_prod_eq,interior_prod_eq,interior_Icc,interior_Icc,interior_Icc]
  refine ⟨(convex_Ioo _ _).prod ((convex_Ioo _ _).prod (convex_Ioo _ _)),?_⟩
  rw [closure_prod_eq,closure_prod_eq,closure_Ioo (by linarith : a.1 ≠ a.1+1),
    closure_Ioo (by linarith : a.2.1 ≠ a.2.1+1),closure_Ioo (by linarith : a.2.2 ≠ a.2.2+1)]

theorem open_box_iff (P : Set Point3) (a : Point3) (Q : Set Point3) :
    (∃ x ∈ interior P ∩ unitCube a, Q = completePiece P a x) ↔
    (∃ y ∈ interior P ∩ interior (unitCube a),
      Q = closure (connectedComponentIn (interior P ∩ interior (unitCube a)) y)) := by
  obtain ⟨conv,reg⟩ := cube_facts a
  constructor
  · rintro ⟨x,hx,rfl⟩
    have h := move_base (U:=interior P) (x:=x) isOpen_interior conv (by rwa [reg])
    rw [reg] at h
    exact h
  · rintro ⟨x,hx,rfl⟩
    refine ⟨x,⟨hx.1,interior_subset hx.2⟩,?_⟩
    have h := completion_at_interior isOpen_interior conv hx
    rw [reg] at h
    exact h.symm
end SmallCover.Draft
