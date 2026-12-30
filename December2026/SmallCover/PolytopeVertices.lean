import SmallCover.AffineCells
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Module

/-! A compact polyhedron has a point whose active constraints determine it.
The proof is geometric and includes lower-dimensional feasible sets. -/
noncomputable section
open scoped Classical BigOperators Topology

namespace SmallCover

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def halfspacePolytope (A : I → E →L[ℝ] ℝ) (b : I → ℝ) : Set E :=
  {x | ∀ i, A i x ≤ b i}

/-- At an extreme point the common nullspace of all active normals is zero. -/
theorem extreme_active_kernel (A : I → E →L[ℝ] ℝ) (b : I → ℝ)
    (x : E) (hx : x ∈ (halfspacePolytope A b).extremePoints ℝ)
    (v : E) (hv : ∀ i, A i x = b i → A i v = 0) : v = 0 := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, x + t • v ∈ halfspacePolytope A b := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hi : A i x = b i
    · exact Filter.Eventually.of_forall fun t => by
        simp [map_add, map_smul, hv i hi, hi]
    · have hlt : A i x < b i := lt_of_le_of_ne (hx.1 i) hi
      have hc : Continuous (fun t : ℝ => A i (x + t • v)) :=
        (A i).continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
      have h := (isOpen_lt hc continuous_const).mem_nhds (show A i (x + (0 : ℝ) • v) < b i by simpa using hlt)
      exact Filter.Eventually.mono h (fun _ ht => ht.le)
  obtain ⟨ε, hε, he⟩ := Metric.mem_nhds_iff.mp hev
  have hplus : x + (ε / 2) • v ∈ halfspacePolytope A b := he (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
    linarith)
  have hminus : x + (-(ε / 2)) • v ∈ halfspacePolytope A b := he (by
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg]
    rw [abs_of_pos (by positivity : (0 : ℝ) < ε / 2)]
    linarith)
  have hseg : x ∈ openSegment ℝ (x + (ε / 2) • v) (x + (-(ε / 2)) • v) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    module
  have heq := (hx.2 hplus hminus hseg).1
  have hz : (ε / 2) • v = 0 := by
    have h := congrArg (fun y : E => y - x) heq
    simpa only [add_sub_cancel_left, sub_self] using h
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)

/-- Compactness supplies an extreme point, so the active-kernel certificate
is a theorem, not an assumption about an LP solver. -/
theorem compact_polytope_active_certificate
    (A : I → E →L[ℝ] ℝ) (b : I → ℝ)
    (hcompact : IsCompact (halfspacePolytope A b))
    (hne : (halfspacePolytope A b).Nonempty) :
    ∃ x ∈ halfspacePolytope A b,
      ∀ v : E, (∀ i, A i x = b i → A i v = 0) → v = 0 := by
  obtain ⟨x, hx⟩ := hcompact.extremePoints_nonempty hne
  exact ⟨x, hx.1, extreme_active_kernel A b x hx⟩

/-- An objective maximizer can be chosen with the same active-kernel
certificate, using an extreme point of the exposed maximizing face. -/
theorem compact_polytope_max_active_certificate
    (A : I → E →L[ℝ] ℝ) (b : I → ℝ) (cost : E →L[ℝ] ℝ)
    (hcompact : IsCompact (halfspacePolytope A b))
    (hne : (halfspacePolytope A b).Nonempty) :
    ∃ x ∈ halfspacePolytope A b,
      (∀ y ∈ halfspacePolytope A b, cost y ≤ cost x) ∧
      ∀ v : E, (∀ i, A i x = b i → A i v = 0) → v = 0 := by
  let P := halfspacePolytope A b
  let F := cost.toExposed P
  have hFexp : IsExposed ℝ P F := ContinuousLinearMap.toExposed.isExposed
  have hFnonempty : F.Nonempty := hcompact.exists_isMaxOn hne cost.continuous.continuousOn
  have hFcompact : IsCompact F := hcompact.of_isClosed_subset
    (hFexp.isClosed hcompact.isClosed) hFexp.subset
  obtain ⟨x, hx⟩ := hFcompact.extremePoints_nonempty hFnonempty
  have hxP := hFexp.isExtreme.extremePoints_subset_extremePoints hx
  exact ⟨x, hx.1.1, hx.1.2, extreme_active_kernel A b x hxP⟩

end SmallCover
