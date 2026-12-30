import SmallCover.ParameterRealization
import SmallCover.SpatialEvents

/-! Explicit integer affine data for the normalized local cube configuration.
The fixed demand cube has lower corner zero. Each moving lower corner has
three independent parameters in [-1,1]. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {J Placement : Type*} [Fintype J] [DecidableEq J]
  [Fintype Placement] [DecidableEq Placement]

def configurationMatrix (A : Matrix J (Fin 3) ℤ) :
    Matrix (CoverPlaneIndex J Placement) (Fin 3) ℤ
  | .inl j, k => A j k
  | .inr (_,j,s), k => if j = k then (if s then -1 else 1) else 0

def configurationParamMatrix :
    Matrix (CoverPlaneIndex J Placement) (Placement × Fin 3) ℤ
  | .inl _, _ => 0
  | .inr (none,_,_), _ => 0
  | .inr (some c,j,s), p => if p = (c,j) then (if s then 1 else -1) else 0

def configurationConstant (b : J → ℤ) : CoverPlaneIndex J Placement → ℤ
  | .inl j => b j
  | .inr (_,_,s) => if s then 1 else 0

def cornersOfParameters (x : Placement × Fin 3 → ℝ) : Placement → Point3 :=
  fun c => vectorPoint (fun j => x (c,j))

def parametersOfCorners (corner : Placement → Point3) : Placement × Fin 3 → ℝ :=
  fun p => coordinate3 p.2 (corner p.1)

theorem coordinate_vectorPoint (x : Fin 3 → ℝ) (j : Fin 3) :
    coordinate3 j (vectorPoint x) = x j := by
  fin_cases j <;> rfl

omit [Fintype Placement] [DecidableEq Placement] in
theorem corners_parameters_inverse (corner : Placement → Point3) :
    cornersOfParameters (parametersOfCorners corner) = corner := by
  ext c <;> rfl

omit [Fintype J] [DecidableEq J] [Fintype Placement] [DecidableEq Placement] in
theorem configurationMatrix_matches (A : Matrix J (Fin 3) ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hA : spatialMatrix f = realMatrix A) :
    spatialMatrix (coverPlanes (Candidate := Placement) f) = realMatrix (configurationMatrix A) := by
  ext r k
  rcases r with j | ⟨c,j,s⟩
  · exact congrFun (congrFun hA j) k
  · cases s <;> fin_cases j <;> fin_cases k <;>
      norm_num [spatialMatrix, coverPlanes, cubeLinear, coordinate3, spatialBasis,
        realMatrix, configurationMatrix]

omit [Fintype J] [DecidableEq J] in
theorem configurationOffsets_matches (b : J → ℤ) (x : Placement × Fin 3 → ℝ) :
    parameterOffsets configurationParamMatrix (configurationConstant b) x =
      coverOffsets (fun j => (b j : ℝ)) 0 (cornersOfParameters x) := by
  ext r
  rcases r with j | ⟨c,j,s⟩
  · simp [parameterOffsets, configurationParamMatrix, configurationConstant, coverOffsets]
  · cases c with
    | none => cases s <;> simp [parameterOffsets, configurationParamMatrix,
        configurationConstant, coverOffsets, cubeBias]
    | some c => cases s <;> simp [parameterOffsets, configurationParamMatrix,
        configurationConstant, coverOffsets, cubeBias, cornersOfParameters,
        coordinate_vectorPoint, ite_mul]

omit [Fintype J] [DecidableEq J] [Fintype Placement] [DecidableEq Placement] in
theorem configurationMatrix_bound (A : Matrix J (Fin 3) ℤ) (bits : ℕ)
    (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits) :
    ∀ r k, |configurationMatrix (Placement := Placement) A r k| ≤ (2 : ℕ)^bits := by
  intro r k
  rcases r with j | ⟨c,j,s⟩
  · exact hA j k
  · dsimp [configurationMatrix]
    split_ifs <;> norm_num
    all_goals exact_mod_cast (Nat.one_le_two_pow (n := bits))

omit [Fintype J] [DecidableEq J] [Fintype Placement] in
theorem configurationParamMatrix_bound (bits : ℕ) :
    ∀ r k, |configurationParamMatrix (J := J) (Placement := Placement) r k| ≤ (2 : ℕ)^bits := by
  intro r k
  rcases r with j | ⟨c,j,s⟩
  · simp [configurationParamMatrix]
  · cases c with
    | none => simp [configurationParamMatrix]
    | some c =>
      dsimp [configurationParamMatrix]
      split_ifs <;> norm_num
      all_goals exact_mod_cast (Nat.one_le_two_pow (n := bits))

def localCandidateExponent (n k bits : ℕ) : ℕ :=
  eventRealizationExponent (n + 6*(k+1)) (3*k) bits

omit [DecidableEq J] in
/-- In the normalized model, arbitrary real cube placements can now be
replaced by actual bounded rational codes preserving every realized label. -/
theorem normalized_configuration_codes (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (K : ℕ) (hK : Fintype.card Placement ≤ K)
    (corner : Placement → Point3)
    (hbox : ∀ c j, -1 ≤ coordinate3 j (corner c) ∧ coordinate3 j (corner c) ≤ 1) :
    ∃ code : Placement → TranslationCode
        (2 ^ localCandidateExponent (Fintype.card J) K bits),
      ConfigurationSigns f (fun j => (b j : ℝ)) 0 corner
        (fun c => translationValue (code c)) := by
  let x := parametersOfCorners corner
  obtain ⟨z,hz,hsigns,q,hq,hqb,p,hp⟩ := bounded_event_parameter_realization
    (configurationMatrix A) configurationParamMatrix (configurationConstant b) bits
    (configurationMatrix_bound A bits hA) (configurationParamMatrix_bound bits)
    x (fun k => hbox k.1 k.2)
  let H := 2 ^ localCandidateExponent (Fintype.card J) K bits
  have hqlow : q ≤ 2 ^ localCandidateExponent (Fintype.card J) (Fintype.card Placement) bits := by
    simpa [localCandidateExponent, CoverPlaneIndex, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_option, Fintype.card_bool, Fintype.card_fin, Nat.mul_comm] using hqb
  have hqH : q ≤ H := by
    apply hqlow.trans
    apply Nat.pow_le_pow_right (by omega)
    unfold localCandidateExponent eventRealizationExponent
    gcongr
  have hc (c : Placement) : ∃ e : TranslationCode H, translationValue e = cornersOfParameters z c := by
    apply translationCode_of_denominator (cornersOfParameters z c) q (p (c,0)) (p (c,1)) (p (c,2))
      (by exact_mod_cast hq) (by exact_mod_cast hqH)
    · exact ⟨(hz (c,0)).1, (hz (c,0)).2, (hz (c,1)).1, (hz (c,1)).2,
        (hz (c,2)).1, (hz (c,2)).2⟩
    · simpa [cornersOfParameters, vectorPoint] using hp (c,0)
    · simpa [cornersOfParameters, vectorPoint] using hp (c,1)
    · simpa [cornersOfParameters, vectorPoint] using hp (c,2)
  let code : Placement → TranslationCode H := fun c => Classical.choose (hc c)
  have hcode : (fun c => translationValue (code c)) = cornersOfParameters z :=
    funext (fun c => Classical.choose_spec (hc c))
  refine ⟨code, ?_⟩
  rw [hcode]
  have he (y : Placement × Fin 3 → ℝ) :
      configurationEvents f (fun j => (b j : ℝ)) 0 (cornersOfParameters y) =
        signEvents (realMatrix (configurationMatrix A))
          (parameterOffsets configurationParamMatrix (configurationConstant b) y) := by
    unfold configurationEvents spatialEvents
    rw [configurationMatrix_matches A f hf, configurationOffsets_matches]
  apply configurationEvents_preserve
  intro r
  have h := (hsigns r).symm
  rw [← he, ← he, corners_parameters_inverse] at h
  exact h

end SmallCover
