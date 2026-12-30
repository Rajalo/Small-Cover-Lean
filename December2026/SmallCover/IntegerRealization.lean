import SmallCover.PolytopeVertices

/-! Rational realization of bounded systems of integer linear inequalities.
Using the active Gram matrix avoids an unproved basic-feasible-solution oracle. -/
noncomputable section
open scoped Classical BigOperators Matrix

namespace SmallCover

variable {I N : Type*} [Fintype I] [Fintype N] [DecidableEq N]

def integerForm (a : N → ℤ) : (N → ℝ) →L[ℝ] ℝ :=
  ∑ j, (a j : ℝ) • ContinuousLinearMap.proj j

omit [DecidableEq N] in
@[simp] theorem integerForm_apply (a : N → ℤ) (x : N → ℝ) :
    integerForm a x = ∑ j, (a j : ℝ) * x j := by
  simp [integerForm]

def realMatrix (A : Matrix I N ℤ) : Matrix I N ℝ := A.map (fun z => (z : ℝ))

omit [DecidableEq N] in
/-- An injective rectangular matrix has an invertible Gram matrix. -/
theorem gram_kernel_zero (A : Matrix I N ℝ)
    (hA : ∀ x, A *ᵥ x = 0 → x = 0) (x : N → ℝ)
    (hx : (Aᵀ * A) *ᵥ x = 0) : x = 0 := by
  rw [← Matrix.mulVec_mulVec] at hx
  have h := congrArg (fun y => x ⬝ᵥ y) hx
  dsimp at h
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_zero] at h
  exact hA x (dotProduct_self_eq_zero.mp h)

theorem gram_det_ne_zero (A : Matrix I N ℝ)
    (hA : ∀ x, A *ᵥ x = 0 → x = 0) : (Aᵀ * A).det ≠ 0 := by
  have hinj : Function.Injective (Aᵀ * A).mulVec := by
    intro x y hxy
    apply sub_eq_zero.mp
    apply gram_kernel_zero A hA
    rw [Matrix.mulVec_sub, hxy, sub_self]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero

/-- Coarse determinant bound, enough to bound the common denominator. -/
theorem integer_det_bound (A : Matrix N N ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ B) :
    |A.det| ≤ (Fintype.card N).factorial * (B : ℤ) ^ Fintype.card N := by
  rw [Matrix.det_apply']
  calc
    _ ≤ ∑ σ : Equiv.Perm N, |(Equiv.Perm.sign σ : ℤ) * ∏ j, A (σ j) j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm N, ∏ j, |A (σ j) j| := by
      simp only [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm N, (B : ℤ) ^ Fintype.card N := by
      apply Finset.sum_le_sum
      intro σ _
      calc
        _ ≤ ∏ _j : N, (B : ℤ) := Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => hA (σ j) j)
        _ = _ := by simp
    _ = _ := by simp [Fintype.card_perm]

/-- A square nonsingular integer system gives one common positive denominator. -/
theorem integer_system_common_denominator (G : Matrix N N ℤ) (h : N → ℤ)
    (x : N → ℝ) (hG : (realMatrix G).det ≠ 0)
    (hx : realMatrix G *ᵥ x = fun j => (h j : ℝ)) :
    ∃ q : ℕ, 0 < q ∧ (q : ℤ) = |G.det| ∧
      ∃ p : N → ℤ, ∀ j, (q : ℝ) * x j = p j := by
  have hdcast : (G.det : ℝ) = (realMatrix G).det := Int.cast_det G
  have hd : G.det ≠ 0 := by intro hzero; simp [hzero] at hdcast; exact hG hdcast.symm
  let u : N → ℤ := G.cramer h
  have hucast : (realMatrix G).cramer (fun j => (h j : ℝ)) = fun j => (u j : ℝ) := by
    funext j
    simp only [u, Matrix.cramer_apply, Int.cast_det, realMatrix]
    congr 1
    ext i k
    simp [Matrix.updateCol_apply]
  have heq : (fun j => (u j : ℝ)) = (G.det : ℝ) • x := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hG)))
    rw [← hucast, Matrix.mulVec_cramer, Matrix.mulVec_smul, hx, hdcast]
  refine ⟨G.det.natAbs, Int.natAbs_pos.mpr hd, Int.natCast_natAbs _,
    fun j => G.det.sign * u j, ?_⟩
  intro j
  have hj := congrFun heq j
  simp only [Pi.smul_apply, smul_eq_mul] at hj
  have hsign := congrArg (fun z : ℤ => (z : ℝ)) (Int.sign_mul_self_eq_abs G.det)
  simp only [Int.cast_mul, Int.cast_abs] at hsign
  rw [Int.cast_mul, hj]
  have hq : (G.det.natAbs : ℝ) = |(G.det : ℝ)| := by
    have hc := congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs G.det)
    simpa only [Int.cast_natCast, Int.cast_abs] using hc
  rw [hq, ← hsign]
  ring

/-- Integer active constraints determining a point yield a bounded common
denominator. The Gram matrix proof permits redundant active constraints. -/
theorem integer_active_denominator (A : Matrix I N ℤ) (b : I → ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ B) (x : N → ℝ)
    (hk : ∀ v : N → ℝ, (∀ i, integerForm (A i) x = (b i : ℝ) → integerForm (A i) v = 0) → v = 0) :
    ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card N).factorial * (Fintype.card I * B ^ 2) ^ Fintype.card N ∧
      ∃ p : N → ℤ, ∀ j, (q : ℝ) * x j = p j := by
  let active (i : I) : Prop := integerForm (A i) x = (b i : ℝ)
  let A₀ : Matrix I N ℤ := fun i j => if active i then A i j else 0
  let b₀ : I → ℤ := fun i => if active i then b i else 0
  let G : Matrix N N ℤ := A₀ᵀ * A₀
  let h : N → ℤ := A₀ᵀ *ᵥ b₀
  have hker : ∀ v, realMatrix A₀ *ᵥ v = 0 → v = 0 := by
    intro v hv
    apply hk v
    intro i hi
    have he := congrFun hv i
    have hai : active i := hi
    rw [integerForm_apply]
    simpa only [realMatrix, Matrix.map_apply, A₀, if_pos hai, Matrix.mulVec, dotProduct, Pi.zero_apply] using he
  have hAx : realMatrix A₀ *ᵥ x = fun i => (b₀ i : ℝ) := by
    funext i
    by_cases hi : active i
    · have hr : integerForm (A i) x = (b i : ℝ) := hi
      rw [integerForm_apply] at hr
      simpa only [realMatrix, Matrix.map_apply, A₀, b₀, if_pos hi, Matrix.mulVec, dotProduct] using hr
    · simp [realMatrix, A₀, b₀, hi, Matrix.mulVec, dotProduct]
  have hG : realMatrix G = (realMatrix A₀)ᵀ * realMatrix A₀ := by
    ext i j
    simp [realMatrix, G, Matrix.mul_apply, Matrix.transpose_apply]
  have hGdet : (realMatrix G).det ≠ 0 := by
    rw [hG]
    exact gram_det_ne_zero (realMatrix A₀) hker
  have hGx : realMatrix G *ᵥ x = fun j => (h j : ℝ) := by
    rw [hG, ← Matrix.mulVec_mulVec, hAx]
    ext j
    simp [h, realMatrix, Matrix.mulVec, dotProduct]
  obtain ⟨q, hq, hqdet, p, hp⟩ := integer_system_common_denominator G h x hGdet hGx
  refine ⟨q, hq, ?_, p, hp⟩
  have hA₀ (i : I) (j : N) : |A₀ i j| ≤ B := by
    dsimp [A₀]
    split_ifs
    · exact hA i j
    · simp
  have hGB (i j : N) : |G i j| ≤ (Fintype.card I * B ^ 2 : ℕ) := by
    dsimp [G, Matrix.mul_apply, Matrix.transpose_apply]
    calc
      _ ≤ ∑ k : I, |A₀ k i * A₀ k j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : I, (B : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, pow_two]
        exact mul_le_mul (hA₀ k i) (hA₀ k j) (abs_nonneg _) (by positivity)
      _ = _ := by simp
  have hd := integer_det_bound G (Fintype.card I * B ^ 2) hGB
  rw [← hqdet] at hd
  exact_mod_cast hd

/-- Every nonempty compact integer polyhedron has a bounded-denominator
rational point, with no assumed LP solver or basic-feasible-solution oracle. -/
theorem compact_integer_polytope_rational (A : Matrix I N ℤ) (b : I → ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ B)
    (hcompact : IsCompact (halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ))))
    (hne : (halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ))).Nonempty) :
    ∃ x ∈ halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ)),
      ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card N).factorial * (Fintype.card I * B ^ 2) ^ Fintype.card N ∧
        ∃ p : N → ℤ, ∀ j, (q : ℝ) * x j = p j := by
  obtain ⟨x, hx, hk⟩ := compact_polytope_active_certificate
    (fun i => integerForm (A i)) (fun i => (b i : ℝ)) hcompact hne
  exact ⟨x, hx, integer_active_denominator A b B hA x hk⟩

/-- The denominator bound also holds for an objective maximizer. This allows
a positive common slack to survive the rational-realization argument. -/
theorem compact_integer_polytope_rational_maximizer (A : Matrix I N ℤ) (b : I → ℤ) (B : ℕ)
    (hA : ∀ i j, |A i j| ≤ B) (cost : (N → ℝ) →L[ℝ] ℝ)
    (hcompact : IsCompact (halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ))))
    (hne : (halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ))).Nonempty) :
    ∃ x ∈ halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ)),
      (∀ y ∈ halfspacePolytope (fun i => integerForm (A i)) (fun i => (b i : ℝ)), cost y ≤ cost x) ∧
      ∃ q : ℕ, 0 < q ∧ q ≤ (Fintype.card N).factorial * (Fintype.card I * B ^ 2) ^ Fintype.card N ∧
        ∃ p : N → ℤ, ∀ j, (q : ℝ) * x j = p j := by
  obtain ⟨x, hx, hmax, hk⟩ := compact_polytope_max_active_certificate
    (fun i => integerForm (A i)) (fun i => (b i : ℝ)) cost hcompact hne
  exact ⟨x, hx, hmax, integer_active_denominator A b B hA x hk⟩

end SmallCover
