import SmallCover.Draft.RawRoutine
import SmallCover.Draft.IndependentGrid

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

open Scheme
variable {q : ℕ} (o : Space) (z : 0 < q)
theorem flat_map (h : flat M) (e : Space ≃ₜ Space) : flat (e '' M) := by
  intro x hx
  rw [← e.image_frontier] at hx
  obtain ⟨x,m,rfl⟩ := hx
  obtain ⟨U,V,l,r,k,a,p⟩ := h x m
  refine ⟨_,V,e.isOpenMap U l,r,mem_image_of_mem _ k,(e.image U).symm.trans a,?_⟩
  intro y
  obtain ⟨w,rfl⟩ := (e.image U).surjective y
  rw [Homeomorph.trans_apply,Homeomorph.symm_apply_apply,← p]
  exact e.injective.mem_set_image

def push (f : Facet) : Facet := (zoom o z f.1,zoom o z f.2.1,zoom o z f.2.2)
theorem homothetic (S : Set Space) :
    zoom o z '' convexHull ℝ S = convexHull ℝ (zoom o z '' S) := by
  let a : Space →ᵃ[ℝ] Space :=
    { toFun := zoom o z
      linear := (q:ℝ) • LinearMap.id
      map_vadd' := by
        intro x y
        funext i
        simp [zoom];ring }
  exact a.image_convexHull S

theorem push_corners (f) : corners (push o z f) = zoom o z '' corners f := by
  simp only [corners,push,image_insert_eq,image_singleton]

theorem push_hull (f) : panel (push o z f) = zoom o z '' panel f := by
  rw [panel,push_corners,panel,homothetic]

theorem push_meet (h : meets f g) : meets (push o z f) (push o z g) := by
  rw [meets,push_hull,push_hull,push_corners,push_corners,← image_inter (zoom o z).injective,
    ← image_inter (zoom o z).injective,h.2,homothetic]
  exact ⟨fun a => h.1 ((image_eq_image (zoom o z).injective).mp a),rfl⟩

theorem push_det (f : Facet) (x) :
    vol (push o z f).1 (push o z f).2.1 (push o z f).2.2 (zoom o z x) =
      (q:ℝ)^3 * vol f.1 f.2.1 f.2.2 x := by
  simp [vol,push,zoom]
  ring

theorem push_sign (h : outside M f) : outside (zoom o z '' M) (push o z f) := by
  intro a b c u v w g
  let x := a • f.1 + b • f.2.1 + c • f.2.2
  have e : a • (push o z f).1 + b • (push o z f).2.1 + c • (push o z f).2.2 = zoom o z x := by
    funext i
    simp [push,zoom,x]
    linear_combination (-(q:ℝ)*o i) * g
  rw [e]
  have r := (zoom o z).symm.continuous.continuousAt (x:=zoom o z x)
  rw [ContinuousAt, Homeomorph.symm_apply_apply] at r
  filter_upwards [r.eventually (h a b c u v w g)] with y t
  obtain ⟨y,rfl⟩ := (zoom o z).surjective y
  rw [Homeomorph.symm_apply_apply] at t
  rw [(zoom o z).injective.mem_set_image,t,push_det]
  constructor
  · exact fun h => mul_neg_of_pos_of_neg (by positivity) h
  intro n
  exact lt_of_not_ge fun h => (not_le_of_gt n) (mul_nonneg (by positivity) h)

theorem transform (S : Sheet M L) : Sheet (zoom o z '' M) (L.map (push o z)) := by
  let e := zoom o z
  refine ⟨e.isOpenMap _ S.op,?_,?_,flat_map S.localChart _,?_,?_,
    List.pairwise_map.mpr (S.shared.imp (fun h => push_meet o z h)),?_⟩
  · rw [← Homeomorph.image_closure]
    exact S.compact.image e.continuous
  · rw [← Homeomorph.image_closure,← Homeomorph.image_interior,S.solid]
  · rw [← Homeomorph.image_frontier,S.cover]
    ext y
    constructor
    · rintro ⟨x,h,rfl⟩
      obtain ⟨f,m,n⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨_, List.mem_map_of_mem m,(push_hull o z f).symm.subset (mem_image_of_mem _ n)⟩
    intro h
    obtain ⟨f,m,t⟩ := mem_iUnion₂.mp h
    obtain ⟨g,l,rfl⟩ := List.mem_map.mp m
    rw [push_hull] at t
    obtain ⟨x,k,rfl⟩ := t
    exact ⟨x,mem_iUnion₂.mpr ⟨g,l,k⟩,rfl⟩
  · intro f h
    obtain ⟨g,l,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,t⟩ := S.proper _ l
    exact ⟨zoom o z x,by rw [push_det];exact mul_ne_zero (by positivity) t⟩
  intro f h
  obtain ⟨g,l,rfl⟩ := List.mem_map.mp h
  exact push_sign o z (S.outward _ l)

end SmallCover.Draft.Clip.Position.Raw

