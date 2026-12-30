import SmallCover.RationalVerifier
import SmallCover.SamplingHistoryInvariant
import SmallCover.BucketDescription

/-! Connect the executable rational verifier to the existing certified search.
The raw routine takes only rational input, original translation codes and
component labels. The proof-carrying wrapper embeds its answer into real
geometry; it does not introduce a new coverage or witness oracle. -/
namespace SmallCover

def rationalCodeVerify {n s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (code : Fin s → TranslationCode H)
    (label : Fin s → Fin n ⊕ (Fin 3 × Bool) → AffineSign) : Option (Fin 3 → ℚ) :=
  RationalVerifier.run A b 0 (fun i => rationalTranslationValue (code i))
    (fun i => rationalPieceBase A b (rationalTranslationValue (code i)) (label i)) inside

def CodeVerifierWitness {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (H : ℕ) (x : Point3) : Prop :=
  ∃ q : Fin 3 → ℚ, x = vectorPoint (fun k => (q k : ℝ)) ∧
    ∃ m, ∃ code : Fin m → TranslationCode H,
      ∃ σ : CoverPlaneIndex (Fin n) (Fin m) → AffineSign,
        q = rationalCoverPoint A b 0 (fun i => rationalTranslationValue (code i)) σ

theorem rationalCodeVerify_reconstructed {n s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (inside : (Fin n → AffineSign) → Bool) (code : Fin s → TranslationCode H)
    (label : Fin s → Fin n ⊕ (Fin 3 × Bool) → AffineSign) (q : Fin 3 → ℚ)
    (hq : rationalCodeVerify A b inside code label = some q) :
    CodeVerifierWitness A b H (vectorPoint (fun k => (q k : ℝ))) := by
  obtain ⟨σ,hσ⟩ := RationalVerifier.run_some_reconstructed A b 0 _ _ inside q hq
  exact ⟨q,rfl,s,code,σ,hσ⟩

section Encoded
noncomputable section
open scoped Classical
variable {n H s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (inside : (Fin n → AffineSign) → Bool) (f : Fin n → Point3 →L[ℝ] ℝ)
  (hf : spatialMatrix f = fun j k => (A j k : ℝ))

abbrev RationalInputRegion := signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)
abbrev RationalInputCandidate := EncodedCandidate f (fun j => (b j : ℝ)) (RationalInputRegion b inside f) H

include hf in
theorem rationalCodeVerify_none (sample : Fin s → RationalInputCandidate (H := H) b inside f) :
    rationalCodeVerify A b inside (fun i => (sample i).1) (fun i => (sample i).2.val.val) = none ↔
      ∀ x ∈ gridDemand (RationalInputRegion b inside f) 0, ∃ i, x ∈ encodedPiece (sample i) := by
  have hbase (i) := rationalCandidateBase_valid A b hf (signRegion_cellwise f _ _) (sample i)
  have h := RationalVerifier.run_none_iff A b 0 (fun i => rationalTranslationValue (sample i).1)
    (fun i => rationalCandidateBase A b (sample i)) inside f hf
    (fun i => by simpa only [rationalTranslationValue_cast] using hbase i)
  have hz : vectorPoint (fun k => ((0 : Fin 3 → ℚ) k : ℝ)) = gridCorner 0 := by
    simp [vectorPoint,gridCorner]
  have hp (i) : completePiece (RationalInputRegion b inside f)
      (vectorPoint (fun k => (rationalTranslationValue (sample i).1 k : ℝ)))
      (vectorPoint (fun k => (rationalCandidateBase A b (sample i) k : ℝ))) = encodedPiece (sample i) := by
    rw [rationalTranslationValue_cast]
    exact rationalCandidateBase_decodes A b hf (signRegion_cellwise f _ _) (sample i)
  simpa only [hz,hp] using h

include hf in
theorem rationalCodeVerify_some (sample : Fin s → RationalInputCandidate (H := H) b inside f)
    (q : Fin 3 → ℚ)
    (hq : rationalCodeVerify A b inside (fun i => (sample i).1) (fun i => (sample i).2.val.val) = some q) :
    vectorPoint (fun k => (q k : ℝ)) ∈ gridDemand (RationalInputRegion b inside f) 0 ∧
      SampleMiss (fun c x => x ∈ encodedPiece c) sample (vectorPoint (fun k => (q k : ℝ))) := by
  have hbase (i) := rationalCandidateBase_valid A b hf (signRegion_cellwise f _ _) (sample i)
  have h := RationalVerifier.run_some_correct A b 0 (fun i => rationalTranslationValue (sample i).1)
    (fun i => rationalCandidateBase A b (sample i)) inside f hf
    (fun i => by simpa only [rationalTranslationValue_cast] using hbase i) q hq
  have hz : vectorPoint (fun k => ((0 : Fin 3 → ℚ) k : ℝ)) = gridCorner 0 := by
    simp [vectorPoint,gridCorner]
  have hp (i) : completePiece (RationalInputRegion b inside f)
      (vectorPoint (fun k => (rationalTranslationValue (sample i).1 k : ℝ)))
      (vectorPoint (fun k => (rationalCandidateBase A b (sample i) k : ℝ))) = encodedPiece (sample i) := by
    rw [rationalTranslationValue_cast]
    exact rationalCandidateBase_decodes A b hf (signRegion_cellwise f _ _) (sample i)
  simpa only [hz,hp] using h

def codeSampleVerifier : SampleVerifier
    (fun (c : RationalInputCandidate (H := H) b inside f) x => x ∈ encodedPiece c)
    (gridDemand (RationalInputRegion b inside f) 0) s := fun sample =>
  match h : rationalCodeVerify A b inside (fun i => (sample i).1) (fun i => (sample i).2.val.val) with
  | none => .inl ⟨(),(rationalCodeVerify_none A b inside f hf sample).mp h⟩
  | some q => .inr ⟨vectorPoint (fun k => (q k : ℝ)),rationalCodeVerify_some A b inside f hf sample q h⟩

theorem codeSampleVerifier_witness (sample : Fin s → RationalInputCandidate (H := H) b inside f)
    (x : {x : Point3 // x ∈ gridDemand (RationalInputRegion b inside f) 0 ∧
      SampleMiss (fun c y => y ∈ encodedPiece c) sample x})
    (hx : codeSampleVerifier A b inside f hf sample = .inr x) : CodeVerifierWitness A b H x.val := by
  unfold codeSampleVerifier at hx
  split at hx
  · cases hx
  next q hr =>
    have he : vectorPoint (fun k => (q k : ℝ)) = x.val :=
      congrArg Subtype.val (Sum.inr.inj hx)
    rw [← he]
    exact rationalCodeVerify_reconstructed A b inside _ _ q hr

end
end Encoded
end SmallCover
