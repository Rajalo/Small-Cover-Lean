import SmallCover.ConstructiveBuckets

/-! Integer halfspace descriptions for bounded-denominator parameter cells.
The lattice dimension is four, independent of the number of events.
This module constructs the inequalities and proves their exact semantics;
it does not implement a polynomial-time lattice-point counter. -/
open scoped BigOperators

namespace SmallCover

def clearingDenominator {I : Type*} [Fintype I] (a : I → ℚ) : ℕ :=
  ∏ i, (a i).den

def clearedCoefficients {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℚ) (i : I) : ℤ :=
  (a i).num * ∏ j ∈ Finset.univ.erase i, ((a j).den : ℤ)

theorem clearingDenominator_pos {I : Type*} [Fintype I] (a : I → ℚ) :
    0 < clearingDenominator a :=
  Finset.prod_pos (fun i _ => (a i).den_pos)

theorem clearedCoefficients_cast {I : Type*} [Fintype I] [DecidableEq I]
    (a : I → ℚ) (i : I) :
    (clearedCoefficients a i : ℚ) = (clearingDenominator a : ℚ)*a i := by
  have hp := Finset.mul_prod_erase Finset.univ (fun j => (a j).den) (Finset.mem_univ i)
  have hn : ((a i).den : ℚ) ≠ 0 := by exact_mod_cast (a i).den_nz
  have he := (div_eq_iff hn).mp (a i).num_div_den
  have hpq : ((a i).den : ℚ)*(∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ)) =
      clearingDenominator a := by exact_mod_cast hp
  dsimp [clearedCoefficients]
  push_cast
  rw [← hpq]
  linear_combination (∏ j ∈ Finset.univ.erase i, ((a j).den : ℚ))*he

structure IntegerRow4 where
  normal : Fin 4 → ℤ
  bound : ℤ
  deriving DecidableEq

def IntegerRow4.holds (row : IntegerRow4) (x : Fin 4 → ℤ) : Prop :=
  (∑ j, row.normal j*x j) ≤ row.bound

def integerRowsHold (rows : List IntegerRow4) (x : Fin 4 → ℤ) : Prop :=
  ∀ row ∈ rows, row.holds x

theorem integerRowsHold_append (rows rows' : List IntegerRow4) (x : Fin 4 → ℤ) :
    integerRowsHold (rows++rows') x ↔ integerRowsHold rows x ∧ integerRowsHold rows' x := by
  simp only [integerRowsHold,List.mem_append]
  aesop

def integerSignRows (a : Fin 4 → ℤ) : AffineSign → List IntegerRow4
  | .negative => [⟨a,-1⟩]
  | .zero => [⟨a,0⟩,⟨fun j => -a j,0⟩]
  | .positive => [⟨fun j => -a j,-1⟩]

theorem integerSignRows_length (a : Fin 4 → ℤ) (s : AffineSign) :
    (integerSignRows a s).length ≤ 2 := by cases s <;> simp [integerSignRows]

theorem integerSignRows_correct (a : Fin 4 → ℤ) (s : AffineSign) (x : Fin 4 → ℤ) :
    integerRowsHold (integerSignRows a s) x ↔
      rationalSign ((∑ j, a j*x j : ℤ) : ℚ) = s := by
  rw [rationalSign_cast,← AffineSign.holds_iff]
  cases s <;> simp [integerRowsHold,integerSignRows,IntegerRow4.holds,
    AffineSign.holds,Finset.sum_neg_distrib,neg_mul] <;> norm_cast <;> omega

def rawTranslationVector (e : RawTranslation) : Fin 4 → ℤ :=
  ![e.1,e.2.1,e.2.2.1,e.2.2.2]

def rawTranslationVectorEquiv : RawTranslation ≃ (Fin 4 → ℤ) where
  toFun := rawTranslationVector
  invFun x := (x 0,x 1,x 2,x 3)
  left_inv _ := rfl
  right_inv x := by funext j; fin_cases j <;> rfl

def rawTranslationPoint (e : RawTranslation) : Fin 3 → ℚ :=
  ![(e.2.1 : ℚ)/e.1,(e.2.2.1 : ℚ)/e.1,(e.2.2.2 : ℚ)/e.1]

def translationBoundRows (H : ℕ) : List IntegerRow4 :=
  [⟨![-1,0,0,0],-1⟩,⟨![1,0,0,0],H⟩,
   ⟨![-1,1,0,0],0⟩,⟨![-1,-1,0,0],0⟩,
   ⟨![-1,0,1,0],0⟩,⟨![-1,0,-1,0],0⟩,
   ⟨![-1,0,0,1],0⟩,⟨![-1,0,0,-1],0⟩]

theorem translationBoundRows_correct (H : ℕ) (e : RawTranslation) :
    integerRowsHold (translationBoundRows H) (rawTranslationVector e) ↔
      e ∈ validTranslations H := by
  simp [integerRowsHold,translationBoundRows,IntegerRow4.holds,rawTranslationVector,
    Fin.sum_univ_succ,validTranslations,rawEncodings]
  omega

def liftedEvent (a : Fin 3 → ℚ) (b : ℚ) : Fin 4 → ℤ :=
  clearedCoefficients ![b,a 0,a 1,a 2]

theorem liftedEvent_sign (a : Fin 3 → ℚ) (b : ℚ) (e : RawTranslation)
    (hq : 0 < e.1) :
    rationalSign ((∑ j, liftedEvent a b j * rawTranslationVector e j : ℤ) : ℚ) =
      rationalSign ((∑ j, a j*rawTranslationPoint e j)+b) := by
  have hqQ : (0 : ℚ) < e.1 := by exact_mod_cast hq
  have hdQ : (0 : ℚ) < clearingDenominator ![b,a 0,a 1,a 2] := by
    exact_mod_cast clearingDenominator_pos ![b,a 0,a 1,a 2]
  have he : ((∑ j, liftedEvent a b j * rawTranslationVector e j : ℤ) : ℚ) =
      (clearingDenominator ![b,a 0,a 1,a 2] : ℚ)*(e.1 : ℚ)*
        ((∑ j, a j*rawTranslationPoint e j)+b) := by
    simp only [Int.cast_sum,Int.cast_mul,liftedEvent,clearedCoefficients_cast]
    simp [rawTranslationVector,rawTranslationPoint,Fin.sum_univ_succ]
    field_simp
    ring
  rw [he]
  have hp := mul_pos hdQ hqQ
  have hn (r : ℚ) :
      (clearingDenominator ![b,a 0,a 1,a 2] : ℚ)*(e.1 : ℚ)*r < 0 ↔ r < 0 := by
    simpa only [mul_zero] using
      (mul_lt_mul_left hp : _*r < _*(0 : ℚ) ↔ r < 0)
  simp only [rationalSign,hn,mul_eq_zero,ne_of_gt hp,false_or]

def parameterCellRows {J : Type*} (rows : List J) (A : Matrix J (Fin 3) ℚ)
    (b : J → ℚ) (s : J → AffineSign) : List IntegerRow4 :=
  rows.flatMap (fun j => integerSignRows (liftedEvent (A j) (b j)) (s j))

theorem parameterCellRows_length {J : Type*} (rows : List J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (s : J → AffineSign) :
    (parameterCellRows rows A b s).length ≤ 2*rows.length := by
  induction rows with
  | nil => simp [parameterCellRows]
  | cons j rows ih =>
    have hj := integerSignRows_length (liftedEvent (A j) (b j)) (s j)
    simp only [parameterCellRows,List.flatMap_cons,List.length_append,List.length_cons] at *
    omega

theorem parameterCellRows_correct {J : Type*} (rows : List J)
    (hrows : ∀ j, j ∈ rows) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (s : J → AffineSign) (e : RawTranslation) (hq : 0 < e.1) :
    integerRowsHold (parameterCellRows rows A b s) (rawTranslationVector e) ↔
      rationalLabelAt A b (rawTranslationPoint e) = s := by
  constructor
  · intro h
    funext j
    exact (liftedEvent_sign (A j) (b j) e hq).symm.trans
      ((integerSignRows_correct _ _ _).mp (fun row hrow =>
        h row (List.mem_flatMap.mpr ⟨j,hrows j,hrow⟩)))
  · intro h row hrow
    obtain ⟨j,_,hrow⟩ := List.mem_flatMap.mp hrow
    apply ((integerSignRows_correct _ _ _).mpr ?_) row hrow
    exact (liftedEvent_sign (A j) (b j) e hq).trans (congrFun h j)

def boundedParameterCellRows {J : Type*} (H : ℕ) (rows : List J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (s : J → AffineSign) : List IntegerRow4 :=
  translationBoundRows H ++ parameterCellRows rows A b s

theorem boundedParameterCellRows_length {J : Type*} (H : ℕ) (rows : List J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (s : J → AffineSign) :
    (boundedParameterCellRows H rows A b s).length ≤ 8+2*rows.length := by
  have h := parameterCellRows_length rows A b s
  simp only [boundedParameterCellRows,List.length_append]
  have ht : (translationBoundRows H).length = 8 := rfl
  omega

theorem boundedParameterCellRows_correct {J : Type*} (H : ℕ) (rows : List J)
    (hrows : ∀ j, j ∈ rows) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (s : J → AffineSign) (e : RawTranslation) :
    integerRowsHold (boundedParameterCellRows H rows A b s) (rawTranslationVector e) ↔
      e ∈ validTranslations H ∧ rationalLabelAt A b (rawTranslationPoint e) = s := by
  have he : integerRowsHold (boundedParameterCellRows H rows A b s) (rawTranslationVector e) ↔
      integerRowsHold (translationBoundRows H) (rawTranslationVector e) ∧
      integerRowsHold (parameterCellRows rows A b s) (rawTranslationVector e) := by
    simp only [boundedParameterCellRows,integerRowsHold,List.mem_append]
    aesop
  rw [he,translationBoundRows_correct]
  constructor
  · rintro ⟨hv,h⟩
    have hq := (translationCode_denominator (⟨e,hv⟩ : TranslationCode H)).1
    change 1 ≤ e.1 at hq
    exact ⟨hv,(parameterCellRows_correct rows hrows A b s e (by omega)).mp h⟩
  · rintro ⟨hv,h⟩
    have hq := (translationCode_denominator (⟨e,hv⟩ : TranslationCode H)).1
    change 1 ≤ e.1 at hq
    exact ⟨hv,(parameterCellRows_correct rows hrows A b s e (by omega)).mpr h⟩

end SmallCover
