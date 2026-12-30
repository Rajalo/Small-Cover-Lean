import SmallCover.SignEvents
import SmallCover.TransportToCodes

/-! The event criterion instantiated on the actual three-dimensional spatial
arrangements used by complete pieces and concrete candidate codes. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def spatialBasis : Fin 3 → Point3 := ![(1,0,0), (0,1,0), (0,0,1)]

def spatialMatrix {J : Type*} (f : J → Point3 →L[ℝ] ℝ) : Matrix J (Fin 3) ℝ :=
  fun j k => f j (spatialBasis k)

def vectorPoint (x : Fin 3 → ℝ) : Point3 := (x 0, x 1, x 2)

theorem spatialMatrix_apply {J : Type*} (f : J → Point3 →L[ℝ] ℝ)
    (j : J) (x : Fin 3 → ℝ) :
    f j (vectorPoint x) = ∑ k, spatialMatrix f j k * x k := by
  have he : vectorPoint x = x 0 • spatialBasis 0 + x 1 • spatialBasis 1 + x 2 • spatialBasis 2 := by
    ext <;> simp [vectorPoint, spatialBasis]
  rw [he, map_add, map_add, map_smul, map_smul, map_smul]
  simp [spatialMatrix, Fin.sum_univ_succ, mul_comm, add_assoc]

def spatialEvents {J : Type*} (f : J → Point3 →L[ℝ] ℝ) :
    (J → ℝ) →ₗ[ℝ] (FMRows 3 (J × Bool) → ℝ) := signEvents (spatialMatrix f)

/-- Equality of signs of a fixed, polynomial-size family of linear offset
expressions implies equality of every realized spatial sign label. -/
theorem spatialEvents_sameRealizedSigns {J : Type*} [Fintype J]
    (f : J → Point3 →L[ℝ] ℝ) (b c : J → ℝ)
    (h : ∀ r, affineSign (spatialEvents f b r) = affineSign (spatialEvents f c r)) :
    SameRealizedSigns f b f c := by
  intro σ
  have he (d : J → ℝ) : (affineCell f d σ).Nonempty ↔
      ∃ x : Fin 3 → ℝ, ∀ j, (σ j).holds ((∑ k, spatialMatrix f j k * x k) + d j) := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨![x.1,x.2.1,x.2.2], fun j => ?_⟩
      rw [← spatialMatrix_apply]
      exact hx j
    · rintro ⟨x,hx⟩
      refine ⟨vectorPoint x, fun j => ?_⟩
      simpa only [affineValue, spatialMatrix_apply] using hx j
  rw [he, he]
  exact signEvents_preserve_realized (spatialMatrix f) b c h σ

theorem spatialEvents_card_bound (J : Type*) [Fintype J] :
    Fintype.card (FMRows 3 (J × Bool)) + 1 ≤ (2 * Fintype.card J + 1) ^ 8 := by
  simpa using signEvents_card_bound (J := J) 3

variable {J Placement : Type*} [Fintype J] [DecidableEq J]
  [Fintype Placement] [DecidableEq Placement]

/-- These are concrete scalar event expressions on a whole cube configuration.
They depend on translations only through the affine offset vector. -/
def configurationEvents (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : Placement → Point3) :
    FMRows 3 (CoverPlaneIndex J Placement × Bool) → ℝ :=
  spatialEvents (coverPlanes f) (coverOffsets b grid corner)

omit [DecidableEq J] [DecidableEq Placement] in
theorem configurationEvents_preserve (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner corner' : Placement → Point3)
    (h : ∀ r, affineSign (configurationEvents f b grid corner r) =
      affineSign (configurationEvents f b grid corner' r)) :
    ConfigurationSigns f b grid corner corner' :=
  spatialEvents_sameRealizedSigns _ _ _ h

/-- The code-transfer theorem now has explicit scalar event hypotheses in
place of the previously assumed equality of realized spatial sign labels. -/
theorem encoded_cover_of_event_signs
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (grid : Point3)
    (corner base : Placement → Point3)
    (hbase : ∀ c, base c ∈ interior P ∩ unitCube (corner c))
    (H : ℕ) (code : Placement → TranslationCode H)
    (hevents : ∀ r, affineSign (configurationEvents f b grid corner r) =
      affineSign (configurationEvents f b grid (fun c => translationValue (code c)) r))
    (S : Finset Placement)
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube grid))) S) :
    ∃ T : Finset (EncodedCandidate f b P H), T.card ≤ S.card ∧
      Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube grid))) T :=
  encoded_cover_of_matching_configuration f b P hP grid corner base hbase H code
    (configurationEvents_preserve f b grid corner _ hevents) S hcover

end SmallCover
