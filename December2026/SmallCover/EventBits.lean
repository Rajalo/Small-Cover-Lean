import SmallCover.WitnessBits
import SmallCover.RationalWitnessEvents
import SmallCover.ConstructiveWitnessPartition

/-! Rational height bounds for the actual fixed-witness event coefficients and
their enumerated parameter representatives. Three eliminations have constant
arithmetic depth, irrespective of the number of witnesses. -/
namespace SmallCover

def rationalEventBits : ℕ → ℕ → ℕ
  | 0, bits => bits
  | n+1, bits => rationalEventBits n (4*bits+1)

theorem fmEvents_bits {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℚ)
    (b : I → ℚ) (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits)
    (hb : ∀ i, RatBits (b i) bits) :
    ∀ r, RatBits (fmEvents A b r) (rationalEventBits n bits) := by
  induction n generalizing I bits with
  | zero => exact hb
  | succ n ih =>
    exact ih (fmMatrix A) (fmRhs A b) (4*bits+1)
      (fmMatrix_bits A bits hA) (fmRhs_bits A b bits hA hb)

theorem signEvents_bits {I : Type*} {n : ℕ} (A : Matrix I (Fin n) ℚ)
    (b : I → ℚ) (bits : ℕ) (hA : ∀ i k, RatBits (A i k) bits)
    (hb : ∀ i, RatBits (b i) bits) :
    ∀ r, RatBits (signEvents A b r) (rationalEventBits n bits) := by
  apply fmEvents_bits
  · rintro ⟨i,s⟩ k
    cases s
    · exact hA i k
    · exact (hA i k).neg
  · rintro ⟨i,s⟩
    cases s
    · exact (hb i).neg
    · exact hb i

theorem rationalEventBits_three (bits : ℕ) : rationalEventBits 3 bits = 64*bits+21 := by
  simp only [rationalEventBits]
  omega

theorem rationalWitnessMatrix_bits {J W : Type*} (A : Matrix J (Fin 3) ℚ)
    (bits : ℕ) (hA : ∀ j k, RatBits (A j k) bits) :
    ∀ i : WitnessPlane J W, ∀ k, RatBits (rationalWitnessMatrix A i k) bits := by
  have h1 := ratBits_one.mono (Nat.zero_le bits)
  intro i k
  rcases i with (j | ⟨w,j⟩) | ⟨j,s⟩
  · exact hA j k
  · simp only [rationalWitnessMatrix]
    split
    · exact h1
    · exact ratBits_zero bits
  · simp only [rationalWitnessMatrix]
    split
    · cases s
      · exact h1
      · exact h1.neg
    · exact ratBits_zero bits

theorem rationalWitnessParam_bits {J W : Type*} (bits : ℕ) :
    ∀ i : WitnessPlane J W, ∀ k, RatBits (rationalWitnessParam i k) bits := by
  have h1 := ratBits_one.mono (Nat.zero_le bits)
  intro i k
  rcases i with j | ⟨j,s⟩
  · exact ratBits_zero bits
  · simp only [rationalWitnessParam]
    split
    · cases s
      · exact h1.neg
      · exact h1
    · exact ratBits_zero bits

theorem rationalWitnessConstant_bits {J W : Type*} (b : J → ℚ) (w : W → Fin 3 → ℚ)
    (bits : ℕ) (hb : ∀ j, RatBits (b j) bits) (hw : ∀ i k, RatBits (w i k) bits) :
    ∀ i, RatBits (rationalWitnessConstant b w i) bits := by
  intro i
  rcases i with (j | ⟨i,k⟩) | ⟨k,s⟩
  · exact hb j
  · exact (hw i k).neg
  · cases s
    · exact ratBits_zero bits
    · exact ratBits_one.mono (Nat.zero_le bits)

theorem rationalWitnessEventMatrix_bits {J W : Type*} (A : Matrix J (Fin 3) ℚ)
    (bits : ℕ) (hA : ∀ j k, RatBits (A j k) bits) :
    ∀ r : WitnessEvent J W, ∀ k, RatBits (rationalWitnessEventMatrix A r k) (64*bits+21) := by
  intro r k
  simpa only [rationalEventBits_three] using
    signEvents_bits (rationalWitnessMatrix A) (fun i : WitnessPlane J W => rationalWitnessParam i k)
      bits (rationalWitnessMatrix_bits A bits hA) (fun i => rationalWitnessParam_bits bits i k) r

theorem rationalWitnessEventBias_bits {J W : Type*} (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (w : W → Fin 3 → ℚ) (bits : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hw : ∀ i k, RatBits (w i k) bits) :
    ∀ r, RatBits (rationalWitnessEventBias A b w r) (64*bits+21) := by
  intro r
  simpa only [rationalEventBits_three] using
    signEvents_bits (rationalWitnessMatrix A) (rationalWitnessConstant b w) bits
      (rationalWitnessMatrix_bits A bits hA) (rationalWitnessConstant_bits b w bits hb hw) r

theorem listedArrangementPoints_bits {J : Type*} (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (bits : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (x : Fin 3 → ℚ) (hx : x ∈ listedArrangementPoints rows fallback A b) :
    ∀ k, RatBits (x k) (616*bits+248) :=
  rationalArrangementPoints_bits _ _ rows.length bits (fun _ _ k => hA _ k)
    (fun _ _ => hb _) x hx

theorem rationalWitnessParameters_bits {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (bits : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hw : ∀ i k, RatBits (w i k) bits) (x : Fin 3 → ℚ)
    (hx : x ∈ rationalWitnessParameters A b w) :
    ∀ k, RatBits (x k) (39424*bits+13184) := by
  have h := listedArrangementPoints_bits _ _ _ _ (64*bits+21)
    (rationalWitnessEventMatrix_bits A bits hA)
    (rationalWitnessEventBias_bits A b w bits hA hb hw) x hx
  have he : 616*(64*bits+21)+248 = 39424*bits+13184 := by omega
  rw [he] at h
  exact h

theorem rationalWitnessLookup_bits {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (bits : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hw : ∀ i k, RatBits (w i k) bits) (a : Fin 3 → ℚ) :
    ∀ k, RatBits (rationalWitnessLookup A b w a k) (39424*bits+13184) :=
  rationalWitnessParameters_bits A b w bits hA hb hw _ (rationalWitnessLookup_mem A b w a)

end SmallCover
