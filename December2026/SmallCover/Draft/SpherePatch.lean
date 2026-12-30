import SmallCover.Draft.RayFrontier

/-! A compact set admitting strictly interior open radial segments has frontier homeomorphic to the unit sphere. Applied locally this avoids a separate choice of joint boxes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Metric Set
variable {S : Set Space} {p : Space}

theorem radial_sphere (hs : IsCompact S) (hp : p ∈ interior S)
    (strict : ∀ x ∈ S, openSegment ℝ p x ⊆ interior S) :
    Nonempty (↥(frontier S) ≃ₜ ↥(sphere (0 : Space) 1)) := by
  have sub := frontier_subset_iff_isClosed.mpr hs.isClosed
  have ne (x : ↥(frontier S)) : (x:Space) ≠ p := fun e => x.property.2 (e.symm ▸ hp)
  let g (x : ↥(frontier S)) : ↥(sphere (0:Space) 1) :=
    ⟨rad p x,by rw [mem_sphere,dist_zero_right,radial_unit (ne x)]⟩
  have mono (x y : ↥(frontier S)) (h : g x = g y) (d : ‖(x:Space)-p‖ ≤ ‖(y:Space)-p‖) :
      x = y := by
    rcases same_ray (ne x) (ne y) (congrArg Subtype.val h) d with e|e
    · exact Subtype.ext e
    exact (x.property.2 (strict y (sub y.property) e)).elim
  have inj : Function.Injective g := by
    intro x y h
    rcases le_total ‖(x:Space)-p‖ ‖(y:Space)-p‖ with d|d
    · exact mono x y h d
    exact (mono y x h.symm d).symm
  have onto : Function.Surjective g := by
    intro y
    have uy : ‖(y:Space)‖ = 1 := by simp
    obtain ⟨r,hr,mem⟩ := exit_ray hs hp y uy
    exact ⟨⟨_,mem⟩,Subtype.ext (rad_ray hr uy)⟩
  have con : Continuous g := by
    apply Continuous.subtype_mk
    have c : Continuous fun x : ↥(frontier S) => (x:Space)-p :=
      continuous_subtype_val.sub continuous_const
    exact (c.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne x)))).smul c
  letI : CompactSpace ↥(frontier S) :=
    isCompact_iff_compactSpace.mp (hs.of_isClosed_subset isClosed_frontier sub)
  let e := Equiv.ofBijective g ⟨inj,onto⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := e) con⟩

/-- Near each point the surface coincides in the ambient coordinates with
an embedded copy of the unit sphere. -/
def SpherePatches (S : Set Space) :=
  ∀ x ∈ frontier S, ∃ U T : Set Space, IsOpen U ∧ x ∈ U ∧
    U ∩ frontier S = U ∩ T ∧ Nonempty (↥T ≃ₜ ↥(sphere (0:Space) 1))

theorem frontier_local {T U : Set Space} (hs : IsClosed S) (ht : IsClosed T)
    (hu : IsOpen U) (eq : U ∩ S = U ∩ T) : U ∩ frontier S = U ∩ frontier T := by
  have i := congrArg interior eq
  simp only [interior_inter,hu.interior_eq] at i
  rw [hs.frontier_eq,ht.frontier_eq]
  ext x
  have g := Set.ext_iff.mp i x
  have h := Set.ext_iff.mp eq x
  simp only [mem_inter_iff,mem_diff] at *
  tauto

end SmallCover.Draft.Stars
