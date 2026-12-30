import SmallCover.Draft.ProjectedArea
import SmallCover.Draft.RayShift
import SmallCover.Draft.FacetPrograms

/-! The vertical coefficient of the supporting equation is nonzero at an actual hit away from projected edges. The supporting equation is formed directly from the two rational edge vectors. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set Grid Events
def deltaV (p : Triple) (i j : Fin 3) : ℝ := (p i j:ℝ)-p 0 j
def normalZ (p : Triple) := deltaV p 1 0*deltaV p 2 1 - deltaV p 1 1*deltaV p 2 0
def support (p : Triple) : Point3 →L[ℝ] ℝ :=
  (deltaV p 1 1*deltaV p 2 2 - deltaV p 1 2*deltaV p 2 1) • coordinate3 0 +
  (deltaV p 1 2*deltaV p 2 0 - deltaV p 1 0*deltaV p 2 2) • coordinate3 1 +
  normalZ p • coordinate3 2

theorem normal_value (p : Triple) {w : Point3} (h : facePoint p w) :
    support p w = support p (uvPoint p 0 0) := by
  obtain ⟨u,v,_,_,_,e⟩ := h
  have eq : w = uvPoint p u v := Prod.ext (e 0) (Prod.ext (e 1) (e 2))
  rw [eq]
  simp [support,normalZ,coordinate3,uvPoint,atUV,deltaV]
  ring

theorem face_closed (p : Triple) : IsClosed {x | facePoint p x} := by
  let D := Icc ((0,0) : ℝ × ℝ) (1,1) ∩ {t | t.1+t.2 ≤ 1}
  let f := fun t : ℝ × ℝ => uvPoint p t.1 t.2
  have e : {x | facePoint p x} = f '' D := by
    ext w
    constructor
    · rintro ⟨u,v,a,b,c,z⟩
      have eq : w = uvPoint p u v := Prod.ext (z 0) (Prod.ext (z 1) (z 2))
      exact ⟨(u,v),⟨⟨⟨a,b⟩,⟨by change u ≤ 1; linarith,by change v ≤ 1; linarith⟩⟩,c⟩,eq.symm⟩
    rintro ⟨t,⟨⟨g,_⟩,z⟩,rfl⟩
    exact param _ _ _ g.1 g.2 z
  rw [e]
  have c : IsCompact D := isCompact_Icc.inter_right (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
  exact (c.image (show Continuous f by unfold f uvPoint atUV; fun_prop)).isClosed

theorem vertical_coeff {x : Point3} {p : Triple} {r : ℝ} (o : avoids p x)
    (h : facePoint p (x.1,x.2.1,r)) : normalZ p ≠ 0 := by
  intro e
  obtain ⟨u,v,_,_,_,g⟩ := h
  rcases flat_projection u v (sub_eq_zero.mp e) with ⟨t,a,b⟩|⟨t,a,b⟩
  · exact o 0 1 t ⟨(g 0).trans (by unfold deltaV at a; linarith),
      (g 1).trans (by unfold deltaV at b; linarith)⟩
  exact o 0 2 t ⟨(g 0).trans (by unfold deltaV at a; linarith),
    (g 1).trans (by unfold deltaV at b; linarith)⟩

end SmallCover.Draft.Ray
