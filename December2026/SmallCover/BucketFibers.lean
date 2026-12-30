import SmallCover.LatticeCells
import SmallCover.ComputedBucketSampling

/-! A bucket has exactly one candidate for each unreduced translation code
in its parameter cell. In particular, its count is independent of which
active old label is fixed. No geometric deduplication is performed. -/
open scoped BigOperators

namespace SmallCover

theorem rationalWitnessLookup_eq_iff {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (q : Fin 3 → ℚ)
    (hq : q ∈ rationalWitnessParameters A b w) (a : Fin 3 → ℚ) :
    rationalWitnessLookup A b w a = q ↔
      rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) a =
        rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) q := by
  have hs := rationalWitnessLookup_label A b w a
  constructor
  · intro h
    rw [h] at hs
    exact hs.symm
  · intro h
    exact listedArrangementPoints_unique _ _ _ _ _ _
      (rationalWitnessLookup_mem A b w a) hq (hs.trans h)

theorem rationalWitnessBuckets_mem_iff {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (q : Fin 3 → ℚ) (s : Fin n ⊕ (Fin 3 × Bool) → AffineSign) :
    (q,s) ∈ rationalWitnessBuckets A b w inside ↔
      q ∈ rationalWitnessParameters A b w ∧ s ∈ rationalActiveLabels A b q inside := by
  simp [rationalWitnessBuckets]

def cellTranslationCodes {J : Type*} [Fintype J] (H : ℕ)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (s : J → AffineSign) : Finset RawTranslation :=
  (validTranslations H).filter (fun e => rationalLabelAt A b (rawTranslationPoint e) = s)

theorem cellTranslationCodes_rows {J : Type*} [Fintype J] (H : ℕ)
    (rows : List J) (hrows : ∀ j, j ∈ rows) (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (s : J → AffineSign) (e : RawTranslation) :
    e ∈ cellTranslationCodes H A b s ↔
      integerRowsHold (boundedParameterCellRows H rows A b s) (rawTranslationVector e) := by
  rw [boundedParameterCellRows_correct H rows hrows]
  simp [cellTranslationCodes]

variable {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

theorem computedBucket_eq_iff
    (B : ↥(rationalWitnessBuckets A b w inside))
    (c : EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)) H) :
    computedCandidateBucket A b w inside hf c = B ↔
      rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
        (rationalTranslationValue c.1) =
      rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1 ∧
        c.2.val.val = B.val.2 := by
  have hB := (rationalWitnessBuckets_mem_iff A b w inside B.val.1 B.val.2).mp B.property
  rw [Subtype.ext_iff]
  change (rationalWitnessLookup A b w (rationalTranslationValue c.1),c.2.val.val) = B.val ↔ _
  rw [← Prod.eta B.val,Prod.mk.injEq,rationalWitnessLookup_eq_iff A b w _ hB.1]

noncomputable def candidateFromCellTranslation
    (B : ↥(rationalWitnessBuckets A b w inside))
    (e : TranslationCode H)
    (he : rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
        (rationalTranslationValue e) =
      rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1) :
    EncodedCandidate f (fun j => (b j : ℝ))
      (signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)) H := by
  classical
  let P := signRegion f (fun j => (b j : ℝ)) (fun s => inside s = true)
  have hB := (rationalWitnessBuckets_mem_iff A b w inside B.val.1 B.val.2).mp B.property
  have hq := (rationalWitnessLookup_eq_iff A b w _ hB.1 _).mpr he
  have hs := rationalWitnessLookup_preserves A b w f hf (rationalTranslationValue e)
  rw [hq,rationalTranslationValue_cast] at hs
  have hb := (rationalActiveLabels_correct A b B.val.1 inside f hf B.val.2).mp hB.2
  have ha := (witness_active_label_iff f (fun j => (b j : ℝ)) _ _ _ hs
    P (signRegion_cellwise _ _ _) B.val.2).mpr hb
  have hc : (affineCell (piecePlanes f) (pieceOffsets (fun j => (b j : ℝ))
      (translationValue e)) B.val.2).Nonempty := ⟨ha.choose,ha.choose_spec.1⟩
  let cell : RealizedAffineCell (piecePlanes f)
      (pieceOffsets (fun j => (b j : ℝ)) (translationValue e)) :=
    ⟨B.val.2,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hc⟩⟩
  exact ⟨e,⟨cell,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩⟩

theorem candidateFromCellTranslation_code
    (B : ↥(rationalWitnessBuckets A b w inside)) (e : TranslationCode H) (he) :
    (candidateFromCellTranslation A b w inside hf B e he).1 = e := rfl

theorem candidateFromCellTranslation_label
    (B : ↥(rationalWitnessBuckets A b w inside)) (e : TranslationCode H) (he) :
    (candidateFromCellTranslation A b w inside hf B e he).2.val.val = B.val.2 := rfl

theorem computed_bucket_count_lattice
    (B : ↥(rationalWitnessBuckets A b w inside)) :
    bucketCount (computedCandidateBucket (H := H) A b w inside hf) B =
      (cellTranslationCodes H (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
        (rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1)).card := by
  classical
  letI : DecidableEq (↥(rationalWitnessBuckets A b w inside)) := Classical.decEq _
  unfold bucketCount
  apply Finset.card_bij (fun c _ => c.1.val)
  · intro c hc
    have h := (computedBucket_eq_iff A b w inside hf B c).mp (Finset.mem_filter.mp hc).2
    exact Finset.mem_filter.mpr ⟨c.1.property,h.1⟩
  · intro c hc d hd he
    have hc' := (computedBucket_eq_iff A b w inside hf B c).mp (Finset.mem_filter.mp hc).2
    have hd' := (computedBucket_eq_iff A b w inside hf B d).mp (Finset.mem_filter.mp hd).2
    rcases c with ⟨ec,sc⟩
    rcases d with ⟨ed,sd⟩
    have hec : ec = ed := Subtype.ext he
    subst ed
    apply congrArg (Sigma.mk ec)
    apply Subtype.ext
    apply Subtype.ext
    exact hc'.2.trans hd'.2.symm
  · intro e he
    obtain ⟨hv,hs⟩ := Finset.mem_filter.mp he
    let code : TranslationCode H := ⟨e,hv⟩
    let c := candidateFromCellTranslation A b w inside hf B code hs
    refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,rfl⟩
    apply (computedBucket_eq_iff A b w inside hf B c).mpr
    exact ⟨hs,rfl⟩

def witnessBucketRows (B : ↥(rationalWitnessBuckets A b w inside)) : List IntegerRow4 :=
  boundedParameterCellRows H (witnessEventRows n t) (rationalWitnessEventMatrix A)
    (rationalWitnessEventBias A b w)
    (rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1)

theorem witnessBucketRows_length (B : ↥(rationalWitnessBuckets A b w inside)) :
    (witnessBucketRows (H := H) A b w inside B).length ≤ 8+2*(2*(n+3*t+6)+1)^8 := by
  have h := boundedParameterCellRows_length H (witnessEventRows n t)
    (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
    (rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1)
  have he := witnessEventRows_length n t
  exact h.trans (by omega)

theorem witnessBucketRows_correct (B : ↥(rationalWitnessBuckets A b w inside)) (e : RawTranslation) :
    integerRowsHold (witnessBucketRows (H := H) A b w inside B) (rawTranslationVector e) ↔
      e ∈ cellTranslationCodes H (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
        (rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1) :=
  (cellTranslationCodes_rows H (witnessEventRows n t) (witnessEventRows_complete n t) _ _ _ e).symm

theorem bucket_count_same_parameter (B D : ↥(rationalWitnessBuckets A b w inside))
    (hq : B.val.1 = D.val.1) :
    bucketCount (computedCandidateBucket (H := H) A b w inside hf) B =
      bucketCount (computedCandidateBucket (H := H) A b w inside hf) D := by
  rw [computed_bucket_count_lattice A b w inside hf B,
    computed_bucket_count_lattice A b w inside hf D,hq]

end SmallCover
