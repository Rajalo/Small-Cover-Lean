import SmallCover.WitnessPartition

/-! Polynomially many equal-weight buckets of actual candidate codes.
Fractions and component labels are not deduplicated: a bucket's multiplicity
is the number of original codes mapping to it. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

def transportWitnessPieceCell (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (c : PieceCell f b P a) :
    PieceCell f b P a' := by
  have hc := (Finset.mem_filter.mp c.property).2
  have ht := (witness_active_label_iff f b w a a' h P hP c.val.val).mp hc
  let σ : RealizedAffineCell (piecePlanes f) (pieceOffsets b a') :=
    ⟨c.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨ht.choose,ht.choose_spec.1⟩⟩⟩
  exact ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩⟩

theorem transportWitnessPieceCell_label (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (c : PieceCell f b P a) :
    (transportWitnessPieceCell f b w a a' h P hP c).val.val = c.val.val := rfl

def witnessParameterBase (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (σ : WitnessParameterCell f b w) : Point3 :=
  Classical.choose (realizedRegion_nonempty (witnessEventLinear f) (witnessEventBias f b w) σ)

omit [DecidableEq J] [DecidableEq W] in
theorem witnessParameterBase_mem (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (σ : WitnessParameterCell f b w) :
    witnessParameterBase f b w σ ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ :=
  Classical.choose_spec (realizedRegion_nonempty _ _ σ)

abbrev GeometricBucket (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3) (P : Set Point3) :=
  Σ σ : WitnessParameterCell f b w, PieceCell f b P (witnessParameterBase f b w σ)

def candidateBucket (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) {H : ℕ}
    (c : EncodedCandidate f b P H) : GeometricBucket f b w P := by
  let σ := Classical.choose (realizedRegion_cover (witnessEventLinear f) (witnessEventBias f b w)
    (encodedCorner c))
  have hc : encodedCorner c ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ :=
    Classical.choose_spec (realizedRegion_cover _ _ (encodedCorner c))
  have hp := witnessParameterBase_mem f b w σ
  have ht := witness_parameter_cell_preserves f b w σ hc hp
  exact ⟨σ,transportWitnessPieceCell f b w (encodedCorner c) (witnessParameterBase f b w σ)
    ht P hP c.2⟩

def geometricBucketExponent (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) (B : GeometricBucket f b w P) : ℕ :=
  witnessHitCount P w (witnessParameterBase f b w B.1)
    (pieceCellBase f b P (witnessParameterBase f b w B.1) B.2)

theorem candidateBucket_exponent (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) {H : ℕ}
    (c : EncodedCandidate f b P H) :
    witnessHitCount P w (encodedCorner c) (encodedBase c) =
      geometricBucketExponent f b w P (candidateBucket f b w P hP c) := by
  unfold candidateBucket geometricBucketExponent
  apply witness_hit_count_constant f b w P hP
  · exact Classical.choose_spec (realizedRegion_cover _ _ (encodedCorner c))
  · exact witnessParameterBase_mem f b w _
  · rfl

omit [DecidableEq W] in
theorem geometricBucket_card_le (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (P : Set Point3) : Fintype.card (GeometricBucket f b w P) ≤
      1024*(Fintype.card J+7)^3*(2*(Fintype.card J+3*Fintype.card W+6)+1)^24 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _σ : WitnessParameterCell f b w, 32*(Fintype.card J+7)^3 :=
      Finset.sum_le_sum fun σ _ => pieceCell_card_le f b P _
    _ = Fintype.card (WitnessParameterCell f b w) * (32*(Fintype.card J+7)^3) := by simp
    _ ≤ (32*(2*(Fintype.card J+3*Fintype.card W+6)+1)^24) * (32*(Fintype.card J+7)^3) :=
      Nat.mul_le_mul_right _ (witness_parameter_cell_count f b w)
    _ = _ := by ring

end SmallCover
