import SmallCover.Draft.JointCenter
import SmallCover.Draft.SpherePatch

/-! A local boundary certificate for the actual union of closed tubes. Only the convex bodies through the point matter, and the wire lemma supplies their common center. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric
variable {E V : Type} [Fintype E] {H : E → Class → V} {A : Finset Class} {ε : ℝ}

theorem Realization.surface (R : Realization H A ε) (co : ∀ i, IsCompact (R.body i))
    (cv : ∀ i, Convex ℝ (R.body i)) : SpherePatches R.solid := by
  have cl : IsClosed R.solid := isClosed_iUnion_of_finite R.closed
  intro x hx
  have m := frontier_subset_iff_isClosed.mpr cl hx
  obtain ⟨v,hv⟩ := R.through_one m
  let B := ⋃ i : {i // x ∈ R.body i}, R.body i
  let D := ⋃ i : {i // x ∉ R.body i}, R.body i
  have cB : IsCompact B := isCompact_iUnion fun i => co i
  have cD : IsClosed D := isClosed_iUnion_of_finite fun i => R.closed i
  have sub (i : Wire E A) (h : x ∈ R.body i) : R.body i ⊆ B :=
    subset_iUnion (fun j : {i // x ∈ R.body i} => R.body j) ⟨i,h⟩
  have ctr (i : Wire E A) (h : x ∈ R.body i) := R.attach i v (hv i h)
  have hp : R.pos v ∈ interior B := by
    obtain ⟨i,h⟩ := mem_iUnion.mp m
    exact interior_mono (sub i h) (ctr i h)
  have hD : x ∈ Dᶜ := by
    intro t
    obtain ⟨i,hi⟩ := mem_iUnion.mp t
    exact i.property hi
  have eq : Dᶜ ∩ R.solid = Dᶜ ∩ B := by
    refine Set.ext fun y => ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,?_⟩⟩
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h.2
      by_cases g : x ∈ R.body i
      · exact sub i g hi
      exact (h.1 (mem_iUnion.mpr ⟨⟨i,g⟩,hi⟩)).elim
    obtain ⟨i,hi⟩ := mem_iUnion.mp h.2
    exact mem_iUnion.mpr ⟨i,hi⟩
  refine ⟨Dᶜ,frontier B,cD.isOpen_compl,hD,
    frontier_local cl cB.isClosed cD.isOpen_compl eq,radial_sphere cB hp ?_⟩
  intro y hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact ((cv i).openSegment_interior_self_subset_interior (ctr i i.property) hi).trans
    (interior_mono (sub i i.property))

theorem tube_surface (R : Realization H A ε) {r : ℝ}
    (body : ∀ i, R.body i = cthickening r (axis H R.pos i)) :
    IsCompact R.solid ∧ SpherePatches R.solid := by
  have co (i) : IsCompact (R.body i) := by
    rw [body]
    exact (isCompact_segment _ _).cthickening
  refine ⟨isCompact_iUnion co,R.surface co ?_⟩
  intro i
  rw [body]
  exact (convex_segment _ _).cthickening r

end SmallCover.Draft.Stars
