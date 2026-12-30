import SmallCover.ListedArrangement
import SmallCover.WitnessPartition
import SmallCover.ConfigurationEncoding

/-! Explicit rational coefficient data for the fixed-witness parameter events.
These definitions use field operations and finite indices only. Correctness
identifies them with the earlier real geometric events. -/
open scoped BigOperators

namespace SmallCover

def rationalWitnessMatrix {J W : Type*} (A : Matrix J (Fin 3) ℚ) :
    Matrix (WitnessPlane J W) (Fin 3) ℚ
  | .inl (.inl j), k => A j k
  | .inl (.inr (_,j)), k => if j = k then 1 else 0
  | .inr (j,s), k => if j = k then (if s then -1 else 1) else 0

def rationalWitnessParam {J W : Type*} : Matrix (WitnessPlane J W) (Fin 3) ℚ
  | .inl _, _ => 0
  | .inr (j,s), k => if j = k then (if s then 1 else -1) else 0

def rationalWitnessConstant {J W : Type*} (b : J → ℚ) (w : W → Fin 3 → ℚ) :
    WitnessPlane J W → ℚ
  | .inl (.inl j) => b j
  | .inl (.inr (i,j)) => -w i j
  | .inr (_,s) => if s then 1 else 0

def rationalWitnessEventMatrix {J W : Type*} (A : Matrix J (Fin 3) ℚ) :
    Matrix (WitnessEvent J W) (Fin 3) ℚ :=
  fun r k => signEvents (rationalWitnessMatrix A) (fun i => rationalWitnessParam i k) r

def rationalWitnessEventBias {J W : Type*} (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (w : W → Fin 3 → ℚ) : WitnessEvent J W → ℚ :=
  signEvents (rationalWitnessMatrix A) (rationalWitnessConstant b w)

theorem rational_fmEvents_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℚ) (b : I → ℚ) :
    fmEvents (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ)) =
      fun r => (fmEvents A b r : ℝ) := by
  induction n generalizing I with
  | zero => rfl
  | succ n ih =>
    have hA : fmMatrix (fun i k => (A i k : ℝ)) = fun r k => (fmMatrix A r k : ℝ) := by
      ext r k
      rcases r with i | ⟨i,j⟩ <;> simp [fmMatrix]
    have hb : fmRhs (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ)) =
        fun r => (fmRhs A b r : ℝ) := by
      ext r
      rcases r with i | ⟨i,j⟩ <;> simp [fmRhs]
    change fmEvents (fmMatrix (fun i k => (A i k : ℝ)))
      (fmRhs (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ))) = _
    rw [hA,hb,ih]
    rfl

theorem rational_signEvents_cast {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℚ) (b : I → ℚ) :
    signEvents (fun i k => (A i k : ℝ)) (fun i => (b i : ℝ)) =
      fun r => (signEvents A b r : ℝ) := by
  have hA : signMatrix (fun i k => (A i k : ℝ)) = fun r k => (signMatrix A r k : ℝ) := by
    ext ⟨i,s⟩ k
    cases s <;> simp [signMatrix]
  have hb : signRhs (R := ℝ) I (fun i => (b i : ℝ)) = fun r => (signRhs (R := ℚ) I b r : ℝ) := by
    ext ⟨i,s⟩
    cases s <;> simp [signRhs]
  simp only [signEvents,LinearMap.comp_apply]
  rw [hA,hb,rational_fmEvents_cast]

theorem rationalWitnessMatrix_matches {J W : Type*} (A : Matrix J (Fin 3) ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    spatialMatrix (witnessPlanes (W := W) f) = fun r k => (rationalWitnessMatrix A r k : ℝ) := by
  ext r k
  rcases r with (j | ⟨i,j⟩) | ⟨j,s⟩
  · exact congrFun (congrFun hf j) k
  · fin_cases j <;> fin_cases k <;>
      norm_num [spatialMatrix,witnessPlanes,piecePlanes,witnessInputPlanes,
        coordinate3,spatialBasis,rationalWitnessMatrix]
  · cases s <;> fin_cases j <;> fin_cases k <;>
      norm_num [spatialMatrix,witnessPlanes,piecePlanes,cubeLinear,
        coordinate3,spatialBasis,rationalWitnessMatrix]

theorem rationalWitnessParam_matches {J W : Type*} (k : Fin 3) :
    (witnessOffsetLinear (J := J) (W := W)) (spatialBasis k) =
      fun r => (rationalWitnessParam r k : ℝ) := by
  ext r
  rcases r with j | ⟨j,s⟩
  · simp [witnessOffsetLinear,rationalWitnessParam]
  · cases s <;> fin_cases j <;> fin_cases k <;>
      norm_num [witnessOffsetLinear,rationalWitnessParam,coordinate3,spatialBasis]

theorem rationalWitnessConstant_matches {J W : Type*} (b : J → ℚ) (w : W → Fin 3 → ℚ) :
    witnessOffsets (fun j => (b j : ℝ)) (fun i => vectorPoint (fun k => (w i k : ℝ))) 0 =
      fun r => (rationalWitnessConstant b w r : ℝ) := by
  ext r
  rcases r with (j | ⟨i,j⟩) | ⟨j,s⟩
  · rfl
  · simp [witnessOffsets,pieceOffsets,witnessInputOffsets,rationalWitnessConstant,
      coordinate_vectorPoint]
  · cases s <;> simp [witnessOffsets,pieceOffsets,cubeBias,rationalWitnessConstant]

theorem rationalWitnessEventMatrix_matches {J W : Type*} [Fintype J] [Fintype W]
    (A : Matrix J (Fin 3) ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    spatialMatrix (witnessEventLinear (W := W) f) =
      fun r k => (rationalWitnessEventMatrix A r k : ℝ) := by
  ext r k
  change signEvents (spatialMatrix (witnessPlanes f)) (witnessOffsetLinear (spatialBasis k)) r = _
  rw [rationalWitnessMatrix_matches A f hf,rationalWitnessParam_matches,rational_signEvents_cast]
  rfl

theorem rationalWitnessEventBias_matches {J W : Type*} [Fintype J] [Fintype W]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (w : W → Fin 3 → ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    witnessEventBias f (fun j => (b j : ℝ)) (fun i => vectorPoint (fun k => (w i k : ℝ))) =
      fun r => (rationalWitnessEventBias A b w r : ℝ) := by
  unfold witnessEventBias spatialEvents
  rw [rationalWitnessMatrix_matches A f hf,rationalWitnessConstant_matches,rational_signEvents_cast]
  rfl

end SmallCover
