import SmallCover.BucketFibers
import SmallCover.CountedSampling
import Mathlib.Data.Nat.Digits

/-! A reversible affine integer index for the original four-integer codes.
An interval restriction on this index adds only two linear inequalities.
This connects binary rank selection to the same four-dimensional counter. -/
open scoped BigOperators

namespace SmallCover

def translationRadix (H : ℕ) : ℕ := 2*H+2

def translationDigits (H : ℕ) (e : RawTranslation) : List ℕ :=
  [(e.2.2.2+H).toNat,(e.2.2.1+H).toNat,(e.2.1+H).toNat,e.1.toNat]

def translationIndex (H : ℕ) (e : RawTranslation) : ℕ :=
  Nat.ofDigits (translationRadix H) (translationDigits H e)

def decodeTranslationIndex (H i : ℕ) : RawTranslation :=
  let digits := Nat.digits (translationRadix H) i
  ((digits.getD 3 0 : ℤ),(digits.getD 2 0 : ℤ)-H,
    (digits.getD 1 0 : ℤ)-H,(digits.getD 0 0 : ℤ)-H)

theorem translationDigits_lt (H : ℕ) (e : RawTranslation) (he : e ∈ validTranslations H) :
    ∀ digit ∈ translationDigits H e, digit < translationRadix H := by
  have hq := translationCode_denominator (⟨e,he⟩ : TranslationCode H)
  change 1 ≤ e.1 ∧ e.1 ≤ H at hq
  have hp := (Finset.mem_filter.mp he).2
  intro digit hd
  simp [translationDigits] at hd
  unfold translationRadix
  rcases hd with rfl | rfl | rfl | rfl <;> omega

theorem decodeTranslationIndex_index (H : ℕ) (e : RawTranslation) (he : e ∈ validTranslations H) :
    decodeTranslationIndex H (translationIndex H e) = e := by
  have hq := translationCode_denominator (⟨e,he⟩ : TranslationCode H)
  change 1 ≤ e.1 ∧ e.1 ≤ H at hq
  have hp := (Finset.mem_filter.mp he).2
  have hd := Nat.digits_ofDigits (translationRadix H) (by unfold translationRadix; omega)
    (translationDigits H e) (translationDigits_lt H e he) (by
      intro h
      simp [translationDigits]
      omega)
  simp only [decodeTranslationIndex,translationIndex,hd]
  rcases e with ⟨q,px,py,pz⟩
  simp [translationDigits]
  dsimp at hp hq
  omega

theorem translationIndex_injective (H : ℕ) :
    Set.InjOn (translationIndex H) (↑(validTranslations H) : Set RawTranslation) := by
  intro e he d hd hi
  rw [← decodeTranslationIndex_index H e he,hi,decodeTranslationIndex_index H d hd]

def translationIndexDepth (H : ℕ) : ℕ := 4*Nat.clog 2 (translationRadix H)

theorem translationIndex_bound (H : ℕ) (e : RawTranslation) (he : e ∈ validTranslations H) :
    translationIndex H e < 2^translationIndexDepth H := by
  have h := Nat.ofDigits_lt_base_pow_length (by unfold translationRadix; omega)
    (translationDigits_lt H e he)
  have hp : translationRadix H ≤ 2^Nat.clog 2 (translationRadix H) :=
    Nat.le_pow_clog (by decide) _
  apply h.trans_le
  change (translationRadix H)^4 ≤ _
  calc
    _ ≤ (2^Nat.clog 2 (translationRadix H))^4 := Nat.pow_le_pow_left hp 4
    _ = _ := by rw [← pow_mul]; congr 1; unfold translationIndexDepth; omega

def translationIndexNormal (H : ℕ) : Fin 4 → ℤ :=
  ![(translationRadix H : ℤ)^3,(translationRadix H : ℤ)^2,translationRadix H,1]

def translationIndexOffset (H : ℕ) : ℤ :=
  H*((translationRadix H : ℤ)^2+translationRadix H+1)

theorem translationIndex_affine (H : ℕ) (e : RawTranslation) (he : e ∈ validTranslations H) :
    (translationIndex H e : ℤ) =
      (∑ j, translationIndexNormal H j * rawTranslationVector e j) + translationIndexOffset H := by
  have hq := translationCode_denominator (⟨e,he⟩ : TranslationCode H)
  change 1 ≤ e.1 ∧ e.1 ≤ H at hq
  have hp := (Finset.mem_filter.mp he).2
  have hx : 0 ≤ e.2.1+(H : ℤ) := by omega
  have hy : 0 ≤ e.2.2.1+(H : ℤ) := by omega
  have hz : 0 ≤ e.2.2.2+(H : ℤ) := by omega
  have hq0 : 0 ≤ e.1 := by omega
  simp [translationIndex,translationDigits,Nat.ofDigits,translationIndexNormal,
    translationIndexOffset,rawTranslationVector,Fin.sum_univ_succ,
    Int.toNat_of_nonneg hx,Int.toNat_of_nonneg hy,Int.toNat_of_nonneg hz,Int.toNat_of_nonneg hq0]
  ring

def translationIndexRows (H lo hi : ℕ) : List IntegerRow4 :=
  [⟨fun j => -translationIndexNormal H j,translationIndexOffset H-(lo : ℤ)⟩,
   ⟨translationIndexNormal H,(hi : ℤ)-1-translationIndexOffset H⟩]

theorem translationIndexRows_correct (H lo hi : ℕ) (e : RawTranslation)
    (he : e ∈ validTranslations H) :
    integerRowsHold (translationIndexRows H lo hi) (rawTranslationVector e) ↔
      lo ≤ translationIndex H e ∧ translationIndex H e < hi := by
  have ha := translationIndex_affine H e he
  simp [translationIndexRows,integerRowsHold,IntegerRow4.holds,neg_mul,Finset.sum_neg_distrib]
  omega

theorem translationIndexDepth_bits {H L : ℕ} (hH : H ≤ 2^L) :
    translationIndexDepth H ≤ 4*(L+2) := by
  apply Nat.mul_le_mul_left
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  have hp : 1 ≤ 2^L := Nat.one_le_pow _ _ (by decide)
  unfold translationRadix
  rw [pow_add]
  norm_num
  omega

end SmallCover
