import SmallCover.Draft.Eight
import SmallCover.GridTranslation
import SmallCover.LocalEncodedBudget

/-! Concrete candidate families in each occupied grid cube, interpreted as
complete pieces in the original region rather than in clipped grid pieces. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover
open Draft

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev GridCandidate (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (P : Set Point3) (H : ℕ) (z : Grid3) :=
  EncodedCandidate f (fun j => (shiftedOffset A b z j : ℝ))
    (localRegion P (gridCorner z)) H

def gridCandidateCorner {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {z : Grid3}
    (c : GridCandidate A b f P H z) : Point3 := encodedCorner c + gridCorner z

def gridCandidateBase {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {z : Grid3}
    (c : GridCandidate A b f P H z) : Point3 := encodedBase c + gridCorner z

def gridCandidatePiece {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {z : Grid3}
    (c : GridCandidate A b f P H z) : Set Point3 :=
  completePiece P (gridCandidateCorner c) (gridCandidateBase c)

theorem gridCandidateBase_valid {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {z : Grid3}
    (c : GridCandidate A b f P H z) :
    gridCandidateBase c ∈ interior P ∩ unitCube (gridCandidateCorner c) := by
  have h := encodedBase_valid c
  rw [local_ambient_preimage] at h
  exact h

theorem gridCandidate_sub_iff {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {z : Grid3}
    (c : GridCandidate A b f P H z) (x : Point3) :
    x-gridCorner z ∈ encodedPiece c ↔ x ∈ gridCandidatePiece c := by
  simpa [encodedPiece, gridCandidatePiece, gridCandidateCorner, gridCandidateBase] using
    completePiece_add_iff P (encodedCorner c) (gridCorner z) (encodedBase c)
      (x-gridCorner z) (encodedBase_valid c)

theorem gridCandidate_card_bound (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (P : Set Point3) (bits : ℕ) (z : Grid3) :
    Fintype.card (GridCandidate A b f P (candidateDenominator (Fintype.card J) bits) z) ≤
      2 ^ (10 + 3*(Fintype.card J+7) +
        4*localCandidateExponent (Fintype.card J) (localBudget (Fintype.card J)) bits) :=
  encodedCandidate_card_le_pow_two f _ _ _

/-- The supplied global benchmark induces a small encoded cover of each actual
closed grid demand. The cap is uniform across all grid positions. -/
theorem grid_encoded_budget {Piece : Type*}
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = realMatrix A) (P : Set Point3)
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (corner base : Piece → Point3) (O : Finset Piece)
    (hbase : ∀ c ∈ O, base c ∈ interior P ∩ unitCube (corner c))
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c)) P O) (z : Grid3) :
    ∃ T : Finset (GridCandidate A b f P (candidateDenominator (Fintype.card J) bits) z),
      T.card ≤ min (localBudget (Fintype.card J))
        (O.filter (fun c => z ∈ cells8 (corner c))).card ∧
      Covers (fun c x => x ∈ gridCandidatePiece c) (gridDemand P z) T := by
  let Oloc := O.filter (fun c => z ∈ cells8 (corner c))
  let v := gridCorner z
  have hvalid (c : Piece) (hc : c ∈ Oloc) := hbase c (Finset.mem_filter.mp hc).1
  have hcov := local8 P
    (fun c => completePiece P (corner c) (base c)) corner O (fun _ _ => isClosed_closure)
    (fun c _ => completePiece_subset_cube P (corner c) (base c)) hcover z
  have hcovloc : Covers
      (fun c x => x ∈ completePiece (localRegion P v) (corner c-v) (base c-v))
      (closure (interior (localRegion P v) ∩ interior (unitCube 0))) Oloc := by
    intro x hx
    have hxd : x+v ∈ gridDemand P z := by
      have h := (gridDemand_sub_iff P z (x+v)).mp
      apply h
      simpa [v] using hx
    obtain ⟨c,hc,hcx⟩ := hcov (x+v) hxd
    refine ⟨c,hc,?_⟩
    simpa using (completePiece_sub_iff P (corner c) v (base c) (x+v) (hvalid c hc)).mpr hcx
  obtain ⟨T,hT,hTcov⟩ := normalized_encoded_budget A (shiftedOffset A b z) f hf
    (localRegion P v) (localRegion_integer_cellwise A b f hf P hP z) bits hA
    (fun c => corner c-v) (fun c => base c-v) Oloc
    (fun c hc => cubes_meet_sub _ _ (cells8_meet (Finset.mem_filter.mp hc).2))
    (fun c hc => local_base_valid P (corner c) v (base c) (hvalid c hc)) hcovloc
  refine ⟨T,hT,?_⟩
  intro x hx
  obtain ⟨c,hc,hcx⟩ := hTcov (x-v) ((gridDemand_sub_iff P z x).mpr hx)
  exact ⟨c,hc,(gridCandidate_sub_iff c x).mp hcx⟩

end SmallCover
