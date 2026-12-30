import SmallCover.MovingCover
import SmallCover.EncodedCandidates

/-! Complete the checked bridge from sign-equivalent cube configurations to
actual finite candidate codes. The downstream modules ConfigurationEncoding
and RationalCover now construct such configurations in the normalized integer model. -/
noncomputable section
open scoped Classical

namespace SmallCover

variable {J Placement : Type*} [Fintype J] [DecidableEq J]
  [Fintype Placement] [DecidableEq Placement]

/-- If a coded replacement configuration preserves the realized overlay
labels, any original complete-piece cover transfers to the concrete encoded
candidate family without increasing its size. -/
theorem encoded_cover_of_matching_configuration
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (grid : Point3)
    (corner base : Placement → Point3)
    (hbase : ∀ c, base c ∈ interior P ∩ unitCube (corner c))
    (H : ℕ) (code : Placement → TranslationCode H)
    (hsigns : ConfigurationSigns f b grid corner (fun c => translationValue (code c)))
    (S : Finset Placement)
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube grid))) S) :
    ∃ T : Finset (EncodedCandidate f b P H), T.card ≤ S.card ∧
      Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube grid))) T := by
  obtain ⟨base', hb', htransport⟩ := completePiece_cover_transport
    f b P hP grid corner (fun c => translationValue (code c)) base hbase hsigns
  exact encodedCandidate_cover_of_codes f b P hP H
    (fun c => translationValue (code c)) base' S _
    (fun c _ => hb' c) (fun c _ => ⟨code c, rfl⟩) ((htransport S).mp hcover)

end SmallCover
