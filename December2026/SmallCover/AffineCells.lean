import SmallCover.AffineSignCount
import SmallCover.ComponentCells
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Actual hyperplane cells: convexity, exact closure formula, and closure
incidence, with no nondegeneracy assumption. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def affineValue (f : E →L[ℝ] ℝ) (b : ℝ) (x : E) : ℝ := f x + b

theorem affineValue_combo (f : E →L[ℝ] ℝ) (b : ℝ) (x y : E)
    (a c : ℝ) (hac : a + c = 1) :
    affineValue f b (a • x + c • y) = a * affineValue f b x + c * affineValue f b y := by
  simp only [affineValue, map_add, map_smul, smul_eq_mul]
  have h := congrArg (fun r : ℝ => r * b) hac
  dsimp at h
  nlinarith only [h]

def AffineSign.weak : AffineSign → ℝ → Prop
  | .negative, r => r ≤ 0
  | .zero, r => r = 0
  | .positive, r => 0 ≤ r

theorem AffineSign.holds_weak (s : AffineSign) {r : ℝ} (h : s.holds r) : s.weak r := by
  cases s <;> simp_all [AffineSign.holds, AffineSign.weak] <;> linarith

theorem AffineSign.convex (s : AffineSign) : Convex ℝ {r : ℝ | s.holds r} := by
  cases s
  · exact convex_Iio 0
  · exact convex_singleton 0
  · exact convex_Ioi 0

theorem AffineSign.isClosed_weak (s : AffineSign) : IsClosed {r : ℝ | s.weak r} := by
  cases s
  · exact isClosed_Iic
  · exact isClosed_singleton
  · exact isClosed_Ici

theorem AffineSign.weak_transfer (s t : AffineSign) {x y : ℝ}
    (hx : t.holds x) (hy : t.holds y) (h : s.weak x) : s.weak y := by
  cases s <;> cases t <;> simp_all [AffineSign.weak, AffineSign.holds] <;> linarith

def affineCell (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) : Set E :=
  {x | ∀ j, (σ j).holds (affineValue (f j) (b j) x)}

def weakAffineCell (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) : Set E :=
  {x | ∀ j, (σ j).weak (affineValue (f j) (b j) x)}

theorem affineCell_convex (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) :
    Convex ℝ (affineCell f b σ) := by
  intro x hx y hy a c ha hc hac j
  rw [affineValue_combo _ _ _ _ _ _ hac]
  exact (σ j).convex (hx j) (hy j) ha hc hac

theorem affineCell_preconnected (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) :
    IsPreconnected (affineCell f b σ) := (affineCell_convex f b σ).isPreconnected

theorem affineCell_cover (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (x : E) :
    ∃ σ, x ∈ affineCell f b σ :=
  ⟨fun j => affineSign (affineValue (f j) (b j) x), fun _ => affineSign_holds _⟩

theorem weakAffineCell_closed (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) :
    IsClosed (weakAffineCell f b σ) := by
  rw [show weakAffineCell f b σ = ⋂ j, {x | (σ j).weak (affineValue (f j) (b j) x)} by
    ext x; simp [weakAffineCell]]
  apply isClosed_iInter
  intro j
  exact (σ j).isClosed_weak.preimage ((f j).continuous.add continuous_const)

theorem affineCell_subset_weak (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign) :
    affineCell f b σ ⊆ weakAffineCell f b σ := fun _ hx j => (σ j).holds_weak (hx j)

/-- Relaxing the strict inequalities describes the closure of every nonempty
cell. Equalities are retained, so this also covers lower-dimensional faces. -/
theorem closure_affineCell (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (σ : J → AffineSign)
    (hne : (affineCell f b σ).Nonempty) :
    closure (affineCell f b σ) = weakAffineCell f b σ := by
  apply Set.Subset.antisymm
  · exact closure_minimal (affineCell_subset_weak f b σ) (weakAffineCell_closed f b σ)
  · obtain ⟨z, hz⟩ := hne
    intro y hy
    have hseg : openSegment ℝ y z ⊆ affineCell f b σ := by
      rintro w ⟨a, c, ha, hc, hac, rfl⟩ j
      rw [affineValue_combo _ _ _ _ _ _ hac]
      have hyj := hy j
      have hzj := hz j
      cases hs : σ j <;> simp only [hs, AffineSign.weak, AffineSign.holds] at *
      · have h1 := mul_nonpos_of_nonneg_of_nonpos ha.le hyj
        have h2 := mul_neg_of_pos_of_neg hc hzj
        linarith
      · simp [hyj, hzj]
      · have h1 := mul_nonneg ha.le hyj
        have h2 := mul_pos hc hzj
        linarith
    exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ y z))

/-- The closure of each cell is a union of cells, including when the cell is
empty or the arrangement has dependent, repeated, or zero normals. -/
theorem affineCell_closure_cellwise (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ : J → AffineSign) : Cellwise (affineCell f b) (closure (affineCell f b σ)) := by
  rcases (affineCell f b σ).eq_empty_or_nonempty with he | hn
  · simp [he, Cellwise]
  · rw [closure_affineCell f b σ hn]
    intro τ hτ y hy
    obtain ⟨x, hx, hxσ⟩ := hτ
    intro j
    exact (σ j).weak_transfer (τ j) (hx j) (hy j) (hxσ j)

variable [Fintype J] [DecidableEq J]

/-- Only realized sign vectors count as cells. -/
abbrev RealizedAffineCell (f : J → E →L[ℝ] ℝ) (b : J → ℝ) :=
  ↥(signFamily (fun j => (f j).toLinearMap) b (fun x => Module.Dual.eval ℝ E x))

def realizedRegion (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ : RealizedAffineCell f b) : Set E := affineCell f b σ.val

theorem realizedRegion_nonempty (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ : RealizedAffineCell f b) : (realizedRegion f b σ).Nonempty := by
  exact (Finset.mem_filter.mp σ.property).2

theorem realizedRegion_cover (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (x : E) :
    ∃ σ, x ∈ realizedRegion f b σ := by
  obtain ⟨σ, hσ⟩ := affineCell_cover f b x
  exact ⟨⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hσ⟩⟩, hσ⟩

theorem realizedRegion_preconnected (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ : RealizedAffineCell f b) : IsPreconnected (realizedRegion f b σ) :=
  affineCell_preconnected f b σ.val

theorem realizedRegion_closure_cellwise (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (σ : RealizedAffineCell f b) :
    Cellwise (realizedRegion f b) (closure (realizedRegion f b σ)) := by
  intro τ hτ
  exact affineCell_closure_cellwise f b σ.val τ.val hτ

theorem realizedAffineCell_card_le [FiniteDimensional ℝ E]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ) (d : ℕ) (hd : Module.finrank ℝ E ≤ d) :
    Fintype.card (RealizedAffineCell f b) ≤ (d + 1) * (2 * Fintype.card J + 1) ^ d := by
  rw [Fintype.card_coe]
  apply signFamily_card_le
  simpa only [Subspace.dual_finrank_eq] using hd

/-- Component-closure trace counting for an actual affine arrangement. All
cell construction, connectivity, closure, and counting obligations are proved. -/
theorem affine_component_closure_trace_bound [FiniteDimensional ℝ E]
    {Candidate I : Type*} [Fintype I] [DecidableEq I]
    (f : J → E →L[ℝ] ℝ) (b : J → ℝ)
    (ambient : Candidate → Set E) (base : Candidate → E)
    (demand : Set E) (sample : I → Candidate)
    (hambient : ∀ i, Cellwise (affineCell f b) (ambient (sample i)))
    (d : ℕ) (hd : Module.finrank ℝ E ≤ d) :
    (traceFamily (fun c x => x ∈ closure (connectedComponentIn (ambient c) (base c)))
      demand sample).card ≤ (d + 1) * (2 * Fintype.card J + 1) ^ d := by
  have h := component_closure_trace_bound (realizedRegion f b)
    (realizedRegion_preconnected f b) (realizedRegion_cover f b)
    (realizedRegion_closure_cellwise f b) ambient base demand sample (by
      intro i σ hσ
      exact hambient i σ.val hσ)
  exact h.trans (realizedAffineCell_card_le f b d hd)

end SmallCover
