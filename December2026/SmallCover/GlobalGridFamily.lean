import SmallCover.GridCandidates

/-! The global finite code consists of a grid index and a local candidate.
Different grid tags and local encodings remain distinct even if their decoded
complete pieces agree. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev GlobalGridCandidate (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (P : Set Point3) (H : ℕ) (Z : Finset Grid3) :=
  (z : Z) × GridCandidate A b f P H z.val

def globalGridCorner {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (c : GlobalGridCandidate A b f P H Z) : Point3 := gridCandidateCorner c.2

def globalGridBase {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (c : GlobalGridCandidate A b f P H Z) : Point3 := gridCandidateBase c.2

def globalGridPiece {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (c : GlobalGridCandidate A b f P H Z) : Set Point3 :=
  completePiece P (globalGridCorner c) (globalGridBase c)

theorem globalGridBase_valid {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (c : GlobalGridCandidate A b f P H Z) :
    globalGridBase c ∈ interior P ∩ unitCube (globalGridCorner c) :=
  gridCandidateBase_valid c.2

theorem globalGridPiece_properties {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (hP : IsClosed P) (c : GlobalGridCandidate A b f P H Z) :
    IsClosed (globalGridPiece c) ∧ IsConnected (globalGridPiece c) ∧
      globalGridPiece c ⊆ P ∧ globalGridPiece c ⊆ unitCube (globalGridCorner c) :=
  ⟨completePiece_closed P _ _, completePiece_connected P _ _ (globalGridBase_valid c),
    completePiece_subset_polyhedron P hP _ _, completePiece_subset_cube P _ _⟩

def liftGridCover {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (z : Z) (T : Finset (GridCandidate A b f P H z.val)) :
    Finset (GlobalGridCandidate A b f P H Z) := T.image (Sigma.mk z)

theorem liftGridCover_card_le {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (z : Z) (T : Finset (GridCandidate A b f P H z.val)) :
    (liftGridCover z T).card ≤ T.card := Finset.card_image_le

theorem liftGridCover_covers {A : Matrix J (Fin 3) ℤ} {b : J → ℤ}
    {f : J → Point3 →L[ℝ] ℝ} {P : Set Point3} {H : ℕ} {Z : Finset Grid3}
    (z : Z) (T : Finset (GridCandidate A b f P H z.val))
    (hT : Covers (fun c x => x ∈ gridCandidatePiece c) (gridDemand P z.val) T) :
    Covers (fun c x => x ∈ globalGridPiece c) (gridDemand P z.val) (liftGridCover z T) := by
  intro x hx
  obtain ⟨c,hc,hcx⟩ := hT x hx
  exact ⟨⟨z,c⟩,Finset.mem_image.mpr ⟨c,hc,rfl⟩,hcx⟩

theorem globalGridCandidate_card_bound (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (P : Set Point3) (bits : ℕ) (Z : Finset Grid3) :
    Fintype.card (GlobalGridCandidate A b f P (candidateDenominator (Fintype.card J) bits) Z) ≤
      2 ^ (Z.card + (10 + 3*(Fintype.card J+7) +
        4*localCandidateExponent (Fintype.card J) (localBudget (Fintype.card J)) bits)) := by
  let B := 10 + 3*(Fintype.card J+7) +
    4*localCandidateExponent (Fintype.card J) (localBudget (Fintype.card J)) bits
  calc
    _ = ∑ z : Z, Fintype.card (GridCandidate A b f P
        (candidateDenominator (Fintype.card J) bits) z.val) := Fintype.card_sigma
    _ ≤ ∑ _z : Z, 2^B := Finset.sum_le_sum fun z _ => gridCandidate_card_bound A b f P bits z.val
    _ = Z.card * 2^B := by simp
    _ ≤ 2^Z.card * 2^B := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := Z.card)).le
    _ = _ := (pow_add 2 Z.card B).symm

end SmallCover
