import SmallCover.EventBits
import SmallCover.TranslationIndex

/-! Binary coefficient bounds for the four-dimensional integer systems used by
bucket counting. Clearing a rational affine form multiplies only four
denominators. The number of witnesses affects row count, not this bound. -/
open scoped BigOperators

namespace SmallCover

theorem clearedCoefficients_bound {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℚ) (bits : ℕ) (h : ∀ i, RatBits (a i) bits) (i : I) :
    |clearedCoefficients a i| ≤ (2 : ℤ)^(Fintype.card I*bits) := by
  have hp : (∏ j ∈ Finset.univ.erase i, |((a j).den : ℤ)|) ≤
      ((2 : ℤ)^bits)^((Finset.univ.erase i).card) := by
    calc
      _ ≤ ∏ _j ∈ Finset.univ.erase i, (2 : ℤ)^bits :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun j _ => by
          simpa using (h j).num_den.2)
      _ = _ := by simp
  have hc : (Finset.univ.erase i).card+1 = Fintype.card I := by
    simpa using Finset.card_erase_add_one (Finset.mem_univ i)
  calc
    _ = |(a i).num| * (∏ j ∈ Finset.univ.erase i, |((a j).den : ℤ)|) := by
      simp only [clearedCoefficients,abs_mul,Finset.abs_prod]
    _ ≤ (2 : ℤ)^bits*((2 : ℤ)^bits)^((Finset.univ.erase i).card) :=
      mul_le_mul (h i).num_den.1 hp (by positivity) (by positivity)
    _ = _ := by rw [← pow_succ',hc,← pow_mul,Nat.mul_comm]

theorem liftedEvent_bound (a : Fin 3 → ℚ) (b : ℚ) (bits : ℕ)
    (ha : ∀ k, RatBits (a k) bits) (hb : RatBits b bits) :
    ∀ k, |liftedEvent a b k| ≤ (2 : ℤ)^(4*bits) := by
  intro k
  apply clearedCoefficients_bound
  intro j
  fin_cases j
  · exact hb
  · exact ha 0
  · exact ha 1
  · exact ha 2

def IntegerRow4.Bits (row : IntegerRow4) (bits : ℕ) : Prop :=
  (∀ k, |row.normal k| ≤ (2 : ℤ)^bits) ∧ |row.bound| ≤ (2 : ℤ)^bits

theorem IntegerRow4.Bits.mono {row : IntegerRow4} {u v : ℕ}
    (h : row.Bits u) (hu : u ≤ v) : row.Bits v := by
  have hp : (2 : ℤ)^u ≤ 2^v := by gcongr; norm_num
  exact ⟨fun k => (h.1 k).trans hp,h.2.trans hp⟩

theorem integerSignRows_bits (a : Fin 4 → ℤ) (s : AffineSign) (bits : ℕ)
    (ha : ∀ k, |a k| ≤ (2 : ℤ)^bits) :
    ∀ row ∈ integerSignRows a s, row.Bits bits := by
  have hp : (1 : ℤ) ≤ 2^bits := one_le_pow₀ (by norm_num)
  intro row hr
  cases s <;> simp only [integerSignRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  · subst row
    exact ⟨ha,by simpa using hp⟩
  · rcases hr with rfl | rfl
    · exact ⟨ha,by positivity⟩
    · exact ⟨fun k => by simpa using ha k,by positivity⟩
  · subst row
    exact ⟨fun k => by simpa using ha k,by simpa using hp⟩

theorem parameterCellRows_bits {J : Type*} (rows : List J) (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (s : J → AffineSign) (bits : ℕ)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits) :
    ∀ row ∈ parameterCellRows rows A b s, row.Bits (4*bits) := by
  intro row hr
  obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
  exact integerSignRows_bits _ _ _ (liftedEvent_bound _ _ bits (hA j) (hb j)) row hr

theorem translationBoundRows_bits (H L : ℕ) (hH : H ≤ 2^L) :
    ∀ row ∈ translationBoundRows H, row.Bits L := by
  have hp : (1 : ℤ) ≤ 2^L := one_le_pow₀ (by norm_num)
  have hH' : (H : ℤ) ≤ 2^L := by exact_mod_cast hH
  intro row hr
  simp only [translationBoundRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    constructor
  all_goals first
    | (intro k; fin_cases k <;> simp_all)
    | simp_all

theorem boundedParameterCellRows_bits {J : Type*} (H L : ℕ) (hH : H ≤ 2^L)
    (rows : List J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (s : J → AffineSign)
    (bits : ℕ) (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits) :
    ∀ row ∈ boundedParameterCellRows H rows A b s, row.Bits (max L (4*bits)) := by
  intro row hr
  rcases List.mem_append.mp hr with ht | hp
  · exact (translationBoundRows_bits H L hH row ht).mono (le_max_left _ _)
  · exact (parameterCellRows_bits rows A b s bits hA hb row hp).mono (le_max_right _ _)

theorem witnessBucketRows_bits {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (B : ↥(rationalWitnessBuckets A b w inside))
    (bits L : ℕ) (hH : H ≤ 2^L) (hA : ∀ j k, RatBits (A j k) bits)
    (hb : ∀ j, RatBits (b j) bits) (hw : ∀ i k, RatBits (w i k) bits) :
    ∀ row ∈ witnessBucketRows (H := H) A b w inside B,
      row.Bits (max L (256*bits+84)) := by
  have h := boundedParameterCellRows_bits H L hH (witnessEventRows n t) _ _
    (rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) B.val.1) (64*bits+21)
    (rationalWitnessEventMatrix_bits A bits hA)
    (rationalWitnessEventBias_bits A b w bits hA hb hw)
  have he : 4*(64*bits+21) = 256*bits+84 := by omega
  rw [he] at h
  exact h

end SmallCover
