import SmallCover.ConfigurationEncoding

/-! Checked rational candidate reduction for the normalized local problem.
The result constructs the bounded codes; event-sign agreement is no longer an
assumption. Full input conversion and the efficient algorithm remain separate. -/
noncomputable section
open scoped Classical

namespace SmallCover

theorem normalized_corner_of_cube_intersection (a : Point3)
    (h : (unitCube a ∩ unitCube 0).Nonempty) :
    ∀ j, -1 ≤ coordinate3 j a ∧ coordinate3 j a ≤ 1 := by
  obtain ⟨x,hxa,hx0⟩ := h
  change a.1 ≤ x.1 ∧ x.1 ≤ a.1+1 ∧ a.2.1 ≤ x.2.1 ∧ x.2.1 ≤ a.2.1+1 ∧
    a.2.2 ≤ x.2.2 ∧ x.2.2 ≤ a.2.2+1 at hxa
  change 0 ≤ x.1 ∧ x.1 ≤ 0+1 ∧ 0 ≤ x.2.1 ∧ x.2.1 ≤ 0+1 ∧
    0 ≤ x.2.2 ∧ x.2.2 ≤ 0+1 at hx0
  intro j
  fin_cases j <;> dsimp [coordinate3] <;> constructor <;> linarith [hxa.1, hxa.2.1,
      hxa.2.2.1, hxa.2.2.2.1, hxa.2.2.2.2.1, hxa.2.2.2.2.2,
      hx0.1, hx0.2.1, hx0.2.2.1, hx0.2.2.2.1, hx0.2.2.2.2.1, hx0.2.2.2.2.2]

variable {J Placement : Type*} [Fintype J] [DecidableEq J]
  [Fintype Placement] [DecidableEq Placement]

/-- A real complete-piece cover by at most K normalized cube placements is
replaced by a cover from the actual finite encoded family, with no size increase.
Its denominator cap depends only on n, K, and the input-normal coefficient bits. -/
theorem normalized_encoded_cover
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (K : ℕ) (hK : Fintype.card Placement ≤ K)
    (corner base : Placement → Point3)
    (hbox : ∀ c j, -1 ≤ coordinate3 j (corner c) ∧ coordinate3 j (corner c) ≤ 1)
    (hbase : ∀ c, base c ∈ interior P ∩ unitCube (corner c))
    (S : Finset Placement)
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube 0))) S) :
    ∃ T : Finset (EncodedCandidate f (fun j => (b j : ℝ)) P
        (2 ^ localCandidateExponent (Fintype.card J) K bits)),
      T.card ≤ S.card ∧ Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube 0))) T := by
  obtain ⟨code,hsigns⟩ := normalized_configuration_codes A b f hf bits hA K hK corner hbox
  exact encoded_cover_of_matching_configuration f (fun j => (b j : ℝ)) P hP 0
    corner base hbase _ code hsigns S hcover

/-- Cube intersection supplies normalization automatically. This is the
geometric condition provided by filtering a cover to one grid demand. -/
theorem intersecting_encoded_cover
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (K : ℕ) (hK : Fintype.card Placement ≤ K)
    (corner base : Placement → Point3)
    (hmeet : ∀ c, (unitCube (corner c) ∩ unitCube 0).Nonempty)
    (hbase : ∀ c, base c ∈ interior P ∩ unitCube (corner c))
    (S : Finset Placement)
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube 0))) S) :
    ∃ T : Finset (EncodedCandidate f (fun j => (b j : ℝ)) P
        (2 ^ localCandidateExponent (Fintype.card J) K bits)),
      T.card ≤ S.card ∧ Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube 0))) T :=
  normalized_encoded_cover A b f hf P hP bits hA K hK corner base
    (fun c => normalized_corner_of_cube_intersection _ (hmeet c)) hbase S hcover

omit [Fintype Placement] in
/-- Only the selected finite set counts toward K; the ambient index type may
be infinite. This is the finite-cover form used after local filtering. -/
theorem finite_intersecting_encoded_cover
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (K : ℕ) (corner base : Placement → Point3) (S : Finset Placement) (hK : S.card ≤ K)
    (hmeet : ∀ c ∈ S, (unitCube (corner c) ∩ unitCube 0).Nonempty)
    (hbase : ∀ c ∈ S, base c ∈ interior P ∩ unitCube (corner c))
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube 0))) S) :
    ∃ T : Finset (EncodedCandidate f (fun j => (b j : ℝ)) P
        (2 ^ localCandidateExponent (Fintype.card J) K bits)),
      T.card ≤ S.card ∧ Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube 0))) T := by
  have hc : Covers (fun c : S => fun x => x ∈ completePiece P (corner c.val) (base c.val))
      (closure (interior P ∩ interior (unitCube 0))) Finset.univ := by
    intro x hx
    obtain ⟨c,hc,hcx⟩ := hcover x hx
    exact ⟨⟨c,hc⟩,Finset.mem_univ _,hcx⟩
  obtain ⟨T,hT,hcov⟩ := intersecting_encoded_cover A b f hf P hP bits hA K
    (by simpa using hK) (fun c : S => corner c.val) (fun c : S => base c.val)
    (fun c => hmeet c.val c.property) (fun c => hbase c.val c.property) Finset.univ hc
  exact ⟨T,by simpa using hT,hcov⟩

end SmallCover
