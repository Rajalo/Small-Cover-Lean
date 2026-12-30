import SmallCover.RationalWitnessEvents

/-! Compute a rational component base directly from a stored candidate label.
The program does not enumerate translations or choose a topological component.
Its geometric correctness is conditional only on the code being valid. -/
namespace SmallCover

def rationalPieceMatrix {J : Type*} (A : Matrix J (Fin 3) ℚ) :
    Matrix (J ⊕ (Fin 3 × Bool)) (Fin 3) ℚ
  | .inl j, k => A j k
  | .inr (j,s), k => if j = k then (if s then -1 else 1) else 0

def rationalPieceOffsets {J : Type*} (b : J → ℚ) (a : Fin 3 → ℚ) :
    J ⊕ (Fin 3 × Bool) → ℚ
  | .inl j => b j
  | .inr (j,s) => if s then a j+1 else -a j

def rationalPieceBase {J : Type*} [Fintype J] (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (a : Fin 3 → ℚ) (σ : J ⊕ (Fin 3 × Bool) → AffineSign) : Fin 3 → ℚ :=
  rationalSignPoint (rationalPieceMatrix A) (rationalPieceOffsets b a) σ

def rationalTranslationValue {H : ℕ} (e : TranslationCode H) : Fin 3 → ℚ :=
  ![(e.val.2.1 : ℚ)/e.val.1,(e.val.2.2.1 : ℚ)/e.val.1,(e.val.2.2.2 : ℚ)/e.val.1]

theorem rationalTranslationValue_cast {H : ℕ} (e : TranslationCode H) :
    vectorPoint (fun k => (rationalTranslationValue e k : ℝ)) = translationValue e := by
  simp [rationalTranslationValue,vectorPoint,translationValue]

theorem rationalPieceMatrix_matches {J : Type*} (A : Matrix J (Fin 3) ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    spatialMatrix (piecePlanes f) = fun r k => (rationalPieceMatrix A r k : ℝ) := by
  ext r k
  rcases r with j | ⟨j,s⟩
  · exact congrFun (congrFun hf j) k
  · cases s <;> fin_cases j <;> fin_cases k <;>
      norm_num [spatialMatrix,piecePlanes,cubeLinear,coordinate3,spatialBasis,rationalPieceMatrix]

theorem rationalPieceOffsets_matches {J : Type*} (b : J → ℚ) (a : Fin 3 → ℚ) :
    pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ))) =
      fun r => (rationalPieceOffsets b a r : ℝ) := by
  ext r
  rcases r with j | ⟨j,s⟩
  · rfl
  · cases s <;> simp [pieceOffsets,cubeBias,coordinate_vectorPoint,rationalPieceOffsets]

theorem rationalPieceBase_mem {J : Type*} [Fintype J] (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (a : Fin 3 → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (σ : J ⊕ (Fin 3 × Bool) → AffineSign)
    (hσ : (affineCell (piecePlanes f)
      (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ).Nonempty) :
    vectorPoint (fun k => (rationalPieceBase A b a σ k : ℝ)) ∈
      affineCell (piecePlanes f)
        (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ := by
  rw [rationalPieceOffsets_matches] at hσ ⊢
  exact rationalSignPoint_spatial (rationalPieceMatrix A) (rationalPieceOffsets b a) σ
    (piecePlanes f) (rationalPieceMatrix_matches A f hf)
    ((rationalSignFeasible_spatial _ _ _ (rationalPieceMatrix_matches A f hf) σ).mpr hσ)

def rationalCandidateBase {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) {f : J → Point3 →L[ℝ] ℝ}
    {P : Set Point3} {H : ℕ} (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) : Fin 3 → ℚ :=
  rationalPieceBase A b (rationalTranslationValue c.1) c.2.val.val

theorem rationalCandidateBase_mem {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) {f : J → Point3 →L[ℝ] ℝ}
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) :
    vectorPoint (fun k => (rationalCandidateBase A b c k : ℝ)) ∈
      realizedRegion (piecePlanes f) (pieceOffsets (fun j => (b j : ℝ)) (encodedCorner c)) c.2.val := by
  have h := rationalPieceBase_mem A b (rationalTranslationValue c.1) f hf c.2.val.val
    (by simpa only [rationalTranslationValue_cast] using
      realizedRegion_nonempty (piecePlanes f) (pieceOffsets (fun j => (b j : ℝ)) (encodedCorner c)) c.2.val)
  simpa only [rationalTranslationValue_cast] using h

theorem rationalCandidateBase_valid {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) {f : J → Point3 →L[ℝ] ℝ}
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) {P : Set Point3}
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P) {H : ℕ}
    (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) :
    vectorPoint (fun k => (rationalCandidateBase A b c k : ℝ)) ∈
      interior P ∩ unitCube (encodedCorner c) := by
  classical
  exact pieceAmbient_cellwise f _ P hP (encodedCorner c) c.2.val.val
    (Finset.mem_filter.mp c.2.property).2 (rationalCandidateBase_mem A b hf c)

/-- The reconstructed rational base decodes to exactly the old complete piece;
the four integers and original sign label are unchanged. -/
theorem rationalCandidateBase_decodes {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) {f : J → Point3 →L[ℝ] ℝ}
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) {P : Set Point3}
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P) {H : ℕ}
    (c : EncodedCandidate f (fun j => (b j : ℝ)) P H) :
    completePiece P (encodedCorner c) (vectorPoint (fun k => (rationalCandidateBase A b c k : ℝ))) =
      encodedPiece c :=
  pieceCell_represents f _ P hP (encodedCorner c) c.2 _ (rationalCandidateBase_mem A b hf c)

end SmallCover
