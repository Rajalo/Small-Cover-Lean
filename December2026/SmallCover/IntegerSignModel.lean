import SmallCover.GlobalEncodedCover

/-! An explicit input interface: integer matrices and offsets, together with a
predicate on three-way signs. No separately supplied normal-map certificate is
needed for this specialization of the assembled global theorem. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def integerSpatialForms {J : Type*} (A : Matrix J (Fin 3) ℤ) : J → Point3 →L[ℝ] ℝ :=
  fun j => ∑ k, (A j k : ℝ) • coordinate3 k

theorem integerSpatialForms_matrix {J : Type*} (A : Matrix J (Fin 3) ℤ) :
    spatialMatrix (integerSpatialForms A) = realMatrix A := by
  ext j k
  fin_cases k <;>
    simp [spatialMatrix, integerSpatialForms, Fin.sum_univ_succ, spatialBasis,
      coordinate3, realMatrix]

def integerSignRegion {J : Type*} (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (inside : (J → AffineSign) → Prop) : Set Point3 :=
  signRegion (integerSpatialForms A) (fun j => (b j : ℝ)) inside

theorem global_integer_sign_cover {J Piece : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq Piece] (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (inside : (J → AffineSign) → Prop)
    (hregular : closure (interior (integerSignRegion A b inside)) = integerSignRegion A b inside)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (corner base : Piece → Point3) (O : Finset Piece)
    (hbase : ∀ c ∈ O, base c ∈ interior (integerSignRegion A b inside) ∩ unitCube (corner c))
    (hcover : Covers (fun c x => x ∈ completePiece (integerSignRegion A b inside) (corner c) (base c))
      (integerSignRegion A b inside) O) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid (integerSignRegion A b inside)) ∧
      Z.card ≤ 8*O.card ∧
      ∃ S : Finset (GlobalGridCandidate A b (integerSpatialForms A)
        (integerSignRegion A b inside) (candidateDenominator (Fintype.card J) bits) Z),
        Covers (fun c x => x ∈ globalGridPiece c) (integerSignRegion A b inside) S ∧
        (S.card : ℝ) ≤ coverApproxFactor (Fintype.card J) * O.card :=
  global_encoded_cover A b (integerSpatialForms A) (integerSpatialForms_matrix A)
    (integerSignRegion A b inside) hregular (signRegion_cellwise _ _ _) bits hA
    corner base O hbase hcover

end SmallCover
