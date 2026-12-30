import SmallCover.CandidateBits

/-! Rational witnesses for the input/cube overlay used by the cover verifier.
Every requested sign cell is reconstructed directly from the fixed input and
candidate corner codes. Its height does not depend on earlier witnesses or on
the number of selected candidates. -/
namespace SmallCover

def rationalCoverMatrix {J I : Type*} (A : Matrix J (Fin 3) ℚ) :
    Matrix (CoverPlaneIndex J I) (Fin 3) ℚ
  | .inl j, k => A j k
  | .inr (_,j,s), k => if j = k then (if s then -1 else 1) else 0

def rationalCoverOffsets {J I : Type*} (b : J → ℚ) (grid : Fin 3 → ℚ)
    (corner : I → Fin 3 → ℚ) : CoverPlaneIndex J I → ℚ
  | .inl j => b j
  | .inr (i,j,s) => if s then (i.elim grid corner) j+1 else -(i.elim grid corner) j

def rationalCoverPoint {J I : Type*} [Fintype J] [Fintype I]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (grid : Fin 3 → ℚ) (corner : I → Fin 3 → ℚ)
    (σ : CoverPlaneIndex J I → AffineSign) : Fin 3 → ℚ :=
  rationalSignPoint (rationalCoverMatrix A) (rationalCoverOffsets b grid corner) σ

theorem rationalCoverMatrix_bits {J I : Type*} (A : Matrix J (Fin 3) ℚ)
    (bits : ℕ) (hA : ∀ j k, RatBits (A j k) bits) :
    ∀ r : CoverPlaneIndex J I, ∀ k, RatBits (rationalCoverMatrix A r k) bits := by
  intro r k
  rcases r with j | ⟨i,j,s⟩
  · exact hA j k
  · exact rationalPieceMatrix_bits A bits hA (.inr (j,s)) k

theorem rationalCoverOffsets_bits {J I : Type*} (b : J → ℚ) (grid : Fin 3 → ℚ)
    (corner : I → Fin 3 → ℚ) (bits L : ℕ) (hb : ∀ j, RatBits (b j) bits)
    (hg : ∀ k, RatBits (grid k) L) (hc : ∀ i k, RatBits (corner i k) L) :
    ∀ r, RatBits (rationalCoverOffsets b grid corner r) (max bits (L+1)) := by
  intro r
  rcases r with j | ⟨i,j,s⟩
  · exact (hb j).mono (le_max_left _ _)
  · apply rationalPieceOffsets_bits b (i.elim grid corner) bits L hb _ (.inr (j,s))
    cases i
    · exact hg
    · exact hc _

theorem rationalCoverPoint_bits {J I : Type*} [Fintype J] [Fintype I]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (grid : Fin 3 → ℚ) (corner : I → Fin 3 → ℚ)
    (σ : CoverPlaneIndex J I → AffineSign) (bits L : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hg : ∀ k, RatBits (grid k) L) (hc : ∀ i k, RatBits (corner i k) L) :
    ∀ k, RatBits (rationalCoverPoint A b grid corner σ k) (616*(max bits (L+1))+248) := by
  simpa only [rationalWitnessBits_three] using
    rationalSignPoint_bits (rationalCoverMatrix A) (rationalCoverOffsets b grid corner) σ _
      (fun r k => (rationalCoverMatrix_bits A bits hA r k).mono (le_max_left _ _))
      (rationalCoverOffsets_bits b grid corner bits L hb hg hc)

theorem rationalCodeCoverPoint_bits {J I : Type*} [Fintype J] [Fintype I] {H : ℕ}
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (code : I → TranslationCode H)
    (σ : CoverPlaneIndex J I → AffineSign) (bits L : ℕ) (hH : H ≤ 2^L)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits) :
    ∀ k, RatBits (rationalCoverPoint A b 0 (fun i => rationalTranslationValue (code i)) σ k)
      (616*(max bits (L+1))+248) :=
  rationalCoverPoint_bits A b 0 _ σ bits L hA hb (fun _ => ratBits_zero L)
    (fun i => rationalTranslationValue_bits hH (code i))

theorem rationalCoverMatrix_matches {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] (A : Matrix J (Fin 3) ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    spatialMatrix (coverPlanes (Candidate := I) f) = fun r k => (rationalCoverMatrix A r k : ℝ) := by
  ext r k
  rcases r with j | ⟨i,j,s⟩
  · exact congrFun (congrFun hf j) k
  · have h := congrFun (congrFun (rationalPieceMatrix_matches A f hf) (.inr (j,s))) k
    exact h

theorem rationalCoverOffsets_matches {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] (b : J → ℚ) (grid : Fin 3 → ℚ) (corner : I → Fin 3 → ℚ) :
    coverOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (grid k : ℝ)))
      (fun i => vectorPoint (fun k => (corner i k : ℝ))) =
      fun r => (rationalCoverOffsets b grid corner r : ℝ) := by
  ext r
  rcases r with j | ⟨i,j,s⟩
  · rfl
  · cases i <;> cases s <;>
      simp [coverOffsets,rationalCoverOffsets,cubeBias,coordinate_vectorPoint]

/-- A realized verifier cell has the directly reconstructed rational witness.
Combined with `rationalCodeCoverPoint_bits`, this provides a uniform small
witness choice for every verification round, even on boundary cells. -/
theorem rationalCoverPoint_mem {J I : Type*} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (grid : Fin 3 → ℚ) (corner : I → Fin 3 → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (σ : CoverPlaneIndex J I → AffineSign)
    (hσ : (affineCell (coverPlanes f)
      (coverOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (grid k : ℝ)))
        (fun i => vectorPoint (fun k => (corner i k : ℝ)))) σ).Nonempty) :
    vectorPoint (fun k => (rationalCoverPoint A b grid corner σ k : ℝ)) ∈
      affineCell (coverPlanes f)
        (coverOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (grid k : ℝ)))
          (fun i => vectorPoint (fun k => (corner i k : ℝ)))) σ := by
  rw [rationalCoverOffsets_matches] at hσ ⊢
  exact rationalSignPoint_spatial _ _ σ _ (rationalCoverMatrix_matches A f hf)
    ((rationalSignFeasible_spatial _ _ _ (rationalCoverMatrix_matches A f hf) σ).mpr hσ)

end SmallCover
