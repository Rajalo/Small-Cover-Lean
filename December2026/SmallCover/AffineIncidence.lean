import SmallCover.AffineCells

/-! Closure incidence between realized affine cells is exactly the sign-face
order. Consequently equal realized sign labels determine equal incidence data;
no generic-position or nonzero-normal hypothesis is required. -/
noncomputable section
open scoped Classical

namespace SmallCover

/-- A face sign is either zero or agrees with the original sign. -/
def SignFace {J : Type*} (τ σ : J → AffineSign) : Prop :=
  ∀ j, τ j = AffineSign.zero ∨ τ j = σ j

theorem AffineSign.weak_iff_face (s t : AffineSign) {r : ℝ} (h : t.holds r) :
    s.weak r ↔ t = .zero ∨ t = s := by
  cases s <;> cases t <;> simp_all [AffineSign.holds, AffineSign.weak] <;> linarith

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mem_closure_affineCell_iff_signFace (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ τ : J → AffineSign) (hσ : (affineCell f b σ).Nonempty)
    {x : E} (hx : x ∈ affineCell f b τ) :
    x ∈ closure (affineCell f b σ) ↔ SignFace τ σ := by
  rw [closure_affineCell f b σ hσ]
  exact forall_congr' fun j => (σ j).weak_iff_face (τ j) (hx j)

theorem affineCell_subset_closure_iff_signFace (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ τ : J → AffineSign) (hσ : (affineCell f b σ).Nonempty)
    (hτ : (affineCell f b τ).Nonempty) :
    affineCell f b τ ⊆ closure (affineCell f b σ) ↔ SignFace τ σ := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hτ
    exact (mem_closure_affineCell_iff_signFace f b σ τ hσ hx).mp (h hx)
  · intro h x hx
    exact (mem_closure_affineCell_iff_signFace f b σ τ hσ hx).mpr h

/-- Equal realized sign patterns, not merely equal numbers of cells. -/
def SameRealizedSigns {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (g : J → F →L[ℝ] ℝ) (c : J → ℝ) : Prop :=
  ∀ σ, (affineCell f b σ).Nonempty ↔ (affineCell g c σ).Nonempty

variable [Fintype J] [DecidableEq J]

/-- Interpret the first arrangement's realized labels in the second one. -/
def matchedRegion {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (g : J → F →L[ℝ] ℝ) (c : J → ℝ) (σ : RealizedAffineCell f b) : Set F :=
  affineCell g c σ.val

theorem matchedRegion_nonempty {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (g : J → F →L[ℝ] ℝ) (c : J → ℝ)
    (h : SameRealizedSigns f b g c) (σ : RealizedAffineCell f b) :
    (matchedRegion f b g c σ).Nonempty := (h σ.val).mp (realizedRegion_nonempty f b σ)

theorem matchedRegion_cover {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (g : J → F →L[ℝ] ℝ) (c : J → ℝ)
    (h : SameRealizedSigns f b g c) (x : F) :
    ∃ σ : RealizedAffineCell f b, x ∈ matchedRegion f b g c σ := by
  obtain ⟨τ, hτ⟩ := affineCell_cover g c x
  have hr := (h τ).mpr ⟨x, hτ⟩
  exact ⟨⟨τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩, hτ⟩

theorem matchedRegion_incidence {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (g : J → F →L[ℝ] ℝ) (c : J → ℝ)
    (h : SameRealizedSigns f b g c) (σ τ : RealizedAffineCell f b) :
    (realizedRegion f b τ ⊆ closure (realizedRegion f b σ)) ↔
      (matchedRegion f b g c τ ⊆ closure (matchedRegion f b g c σ)) := by
  rw [show realizedRegion f b τ = affineCell f b τ.val from rfl,
    show realizedRegion f b σ = affineCell f b σ.val from rfl,
    affineCell_subset_closure_iff_signFace f b σ.val τ.val
      (realizedRegion_nonempty f b σ) (realizedRegion_nonempty f b τ)]
  exact (affineCell_subset_closure_iff_signFace g c σ.val τ.val
    (matchedRegion_nonempty f b g c h σ) (matchedRegion_nonempty f b g c h τ)).symm

end SmallCover
