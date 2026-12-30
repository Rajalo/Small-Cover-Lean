import SmallCover.AffineIncidence
import SmallCover.CellTransport

/-! Actual affine arrangements with the same realized labels have matching
finite cell systems, hence matching topology for all cellwise constructions. -/
noncomputable section
open scoped Classical

namespace SmallCover

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype J] [DecidableEq J]

def affineCellSystem (f : J → E →L[ℝ] ℝ) (b : J → ℝ) :
    CellSystem E (RealizedAffineCell f b) where
  region := realizedRegion f b
  nonempty := realizedRegion_nonempty f b
  preconnected := realizedRegion_preconnected f b
  cover := realizedRegion_cover f b
  frontier := realizedRegion_closure_cellwise f b

def matchedAffineCellSystem (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (g : J → F →L[ℝ] ℝ) (c : J → ℝ) (h : SameRealizedSigns f b g c) :
    CellSystem F (RealizedAffineCell f b) where
  region := matchedRegion f b g c
  nonempty := matchedRegion_nonempty f b g c h
  preconnected := fun σ => affineCell_preconnected g c σ.val
  cover := matchedRegion_cover f b g c h
  frontier := fun σ τ hτ => affineCell_closure_cellwise g c σ.val τ.val hτ

theorem affineCellSystem_sameIncidence (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (g : J → F →L[ℝ] ℝ) (c : J → ℝ) (h : SameRealizedSigns f b g c) :
    (affineCellSystem f b).SameIncidence (matchedAffineCellSystem f b g c h) :=
  fun τ σ => matchedRegion_incidence f b g c h σ τ

/-- Any predicate on signs specifies matching subsets in the two arrangements. -/
theorem affineCellSystem_matched_predicate (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (g : J → F →L[ℝ] ℝ) (c : J → ℝ) (h : SameRealizedSigns f b g c)
    (inside : (J → AffineSign) → Prop) :
    CellSystem.MatchedSets (affineCellSystem f b) (matchedAffineCellSystem f b g c h)
      {x | inside (fun j => affineSign (affineValue (f j) (b j) x))}
      {y | inside (fun j => affineSign (affineValue (g j) (c j) y))} := by
  intro σ x hx y hy
  have hxσ : (fun j => affineSign (affineValue (f j) (b j) x)) = σ.val := by
    funext j
    exact (AffineSign.holds_iff _ _).mp (hx j)
  have hyσ : (fun j => affineSign (affineValue (g j) (c j) y)) = σ.val := by
    funext j
    exact (AffineSign.holds_iff _ _).mp (hy j)
  change inside _ ↔ inside _
  rw [hxσ, hyσ]

end SmallCover
