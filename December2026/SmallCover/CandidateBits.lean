import SmallCover.EventBits
import SmallCover.RationalPieceDecoder

/-! Height bounds for unreduced candidate codes and their computed rational
component bases. These bounds do not depend on the number of reweighting steps. -/
namespace SmallCover

theorem rationalTranslationValue_bits {H L : ℕ} (hH : H ≤ 2^L) (e : TranslationCode H) :
    ∀ k, RatBits (rationalTranslationValue e k) L := by
  have hq := translationCode_denominator e
  have hp := (Finset.mem_filter.mp e.property).2
  have hH' : (H : ℤ) ≤ 2^L := by exact_mod_cast hH
  have hq' : e.val.1 ≤ (2 : ℤ)^L := hq.2.trans hH'
  have hx : |e.val.2.1| ≤ (2 : ℤ)^L := (abs_le.mpr ⟨hp.1,hp.2.1⟩).trans hq'
  have hy : |e.val.2.2.1| ≤ (2 : ℤ)^L := (abs_le.mpr ⟨hp.2.2.1,hp.2.2.2.1⟩).trans hq'
  have hz : |e.val.2.2.2| ≤ (2 : ℤ)^L := (abs_le.mpr ⟨hp.2.2.2.2.1,hp.2.2.2.2.2⟩).trans hq'
  intro k
  fin_cases k
  · exact ⟨e.val.2.1,e.val.1,rfl,hq.1,hx,hq'⟩
  · exact ⟨e.val.2.2.1,e.val.1,rfl,hq.1,hy,hq'⟩
  · exact ⟨e.val.2.2.2,e.val.1,rfl,hq.1,hz,hq'⟩

theorem rationalPieceMatrix_bits {J : Type*} (A : Matrix J (Fin 3) ℚ)
    (bits : ℕ) (hA : ∀ j k, RatBits (A j k) bits) :
    ∀ r k, RatBits (rationalPieceMatrix A r k) bits := by
  intro r k
  rcases r with j | ⟨j,s⟩
  · exact hA j k
  · simp only [rationalPieceMatrix]
    split
    · cases s
      · exact ratBits_one.mono (Nat.zero_le bits)
      · exact ratBits_one.neg.mono (Nat.zero_le bits)
    · exact ratBits_zero bits

theorem rationalPieceOffsets_bits {J : Type*} (b : J → ℚ) (a : Fin 3 → ℚ)
    (bits L : ℕ) (hb : ∀ j, RatBits (b j) bits) (ha : ∀ k, RatBits (a k) L) :
    ∀ r, RatBits (rationalPieceOffsets b a r) (max bits (L+1)) := by
  intro r
  rcases r with j | ⟨j,s⟩
  · exact (hb j).mono (le_max_left _ _)
  · cases s
    · exact (ha j).neg.mono (by omega)
    · exact ((ha j).add ratBits_one).mono (by omega)

theorem rationalPieceBase_bits {J : Type*} [Fintype J] (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (a : Fin 3 → ℚ) (σ : J ⊕ (Fin 3 × Bool) → AffineSign)
    (bits L : ℕ) (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (ha : ∀ k, RatBits (a k) L) :
    ∀ k, RatBits (rationalPieceBase A b a σ k) (616*(max bits (L+1))+248) := by
  simpa only [rationalWitnessBits_three] using
    rationalSignPoint_bits (rationalPieceMatrix A) (rationalPieceOffsets b a) σ _
      (fun r k => (rationalPieceMatrix_bits A bits hA r k).mono (le_max_left _ _))
      (rationalPieceOffsets_bits b a bits L hb ha)

theorem rationalCandidateBase_bits {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) {f : J → Point3 →L[ℝ] ℝ}
    {P : Set Point3} {H : ℕ} (c : EncodedCandidate f (fun j => (b j : ℝ)) P H)
    (bits L : ℕ) (hH : H ≤ 2^L) (hA : ∀ j k, RatBits (A j k) bits)
    (hb : ∀ j, RatBits (b j) bits) :
    ∀ k, RatBits (rationalCandidateBase A b c k) (616*(max bits (L+1))+248) :=
  rationalPieceBase_bits A b _ _ bits L hA hb (rationalTranslationValue_bits hH c.1)

end SmallCover
