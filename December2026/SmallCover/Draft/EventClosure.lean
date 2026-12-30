import SmallCover.SpatialEvents
import SmallCover.EventBits

/-! Lemma 3. All component labels, including the lower-dimensional closure labels, and every inclusion between unions. Parameter dimension is arbitrary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open CellSystem Set
variable {J I : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] [DecidableEq J] in
theorem event_columns (A : Matrix J (Fin 3) ℚ) (b : I → J → ℚ) (B : ℕ)
    (hA : ∀ j k, RatBits (A j k) B) (hb : ∀ i j, RatBits (b i j) B) :
    ∀ i r, RatBits (signEvents A (b i) r) (64*B+21) := by
  rw [← rationalEventBits_three]
  exact fun i => signEvents_bits A (b i) B hA (hb i)

omit [Fintype J] [DecidableEq J] in
theorem event_affine [Fintype I] (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (M : I → J → ℚ) (p : I → ℝ) :
    signEvents (fun j k => (A j k:ℝ))
      ((fun j => (b j:ℝ)) + ∑ i, p i • (fun j => (M i j:ℝ))) =
      (fun r => (signEvents A b r:ℝ)) + ∑ i, p i • (fun r => (signEvents A (M i) r:ℝ)) := by
  rw [map_add,map_sum,rational_signEvents_cast]
  simp_rw [map_smul,rational_signEvents_cast]

abbrev DefinedBy (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (p : (J → AffineSign) → Prop) :=
  {x | p (fun j => affineSign (affineValue (f j) (b j) x))}

theorem event_components (f : J → Point3 →L[ℝ] ℝ) (b c : J → ℝ)
    (h : ∀ r, affineSign (spatialEvents f b r) = affineSign (spatialEvents f c r))
    (p : I → (J → AffineSign) → Prop) (u : I → RealizedAffineCell f b) :
    let D := affineCellSystem f b
    let E := matchedAffineCellSystem f b f c (spatialEvents_sameRealizedSigns f b c h)
    let C := fun i => connectedComponentIn (DefinedBy f b (p i)) (D.base (u i))
    let C' := fun i => connectedComponentIn (DefinedBy f c (p i)) (E.base (u i))
    (∀ i, MatchedSets D E (C i) (C' i) ∧ MatchedSets D E (closure (C i)) (closure (C' i))) ∧
    (∀ S T : Set I, ((⋃ i ∈ S, closure (C i)) ⊆ ⋃ i ∈ T, closure (C i)) ↔
      ((⋃ i ∈ S, closure (C' i)) ⊆ ⋃ i ∈ T, closure (C' i))) := by
  intro D E C C'
  have same := spatialEvents_sameRealizedSigns f b c h
  have inc := affineCellSystem_sameIncidence f b f c same
  have hc (i : I) : MatchedSets D E (C i) (C' i) :=
    (affineCellSystem_matched_predicate f b f c same (p i)).component inc (u i)
  have both (S : Set I) :
      MatchedSets D E (⋃ i ∈ S, closure (C i)) (⋃ i ∈ S, closure (C' i)) := by
    intro j x hx y hy
    simp only [mem_iUnion,exists_prop]
    exact exists_congr fun i => and_congr_right fun _ => (hc i).closure inc j x hx y hy
  refine ⟨fun i => ⟨hc i,(hc i).closure inc⟩,?_⟩
  intro S T
  constructor
  · intro h y hy
    obtain ⟨j,hj⟩ := E.cover y
    exact (both T j _ (D.base_mem j) y hj).mp (h ((both S j _ (D.base_mem j) y hj).mpr hy))
  · intro h x hx
    obtain ⟨j,hj⟩ := D.cover x
    exact (both T j x hj _ (E.base_mem j)).mpr (h ((both S j x hj _ (E.base_mem j)).mp hx))

end SmallCover.Draft.Events
