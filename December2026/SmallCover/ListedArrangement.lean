import SmallCover.RationalWitness
import Mathlib.Data.List.ProdSigma

/-! Explicit row lists for elimination and arrangement enumeration. The lists
avoid a noncomputable equivalence between an abstract finite type and Fin.
Duplicate rows are harmless; no unrealized sign words are exhaustively scanned. -/
namespace SmallCover

def fmRowList {I : Type*} (rows : List I) : List (FMRow I) :=
  rows.map Sum.inl ++ (rows.product rows).map Sum.inr

def fmEventList : (d : ℕ) → {I : Type*} → List I → List (FMRows d I)
  | 0, _, rows => rows
  | d+1, _, rows => fmEventList d (fmRowList rows)

theorem fmRowList_complete {I : Type*} (rows : List I) (h : ∀ i, i ∈ rows) :
    ∀ r : FMRow I, r ∈ fmRowList rows := by
  intro r
  rcases r with i | ⟨i,j⟩ <;> simp [fmRowList,h]

theorem fmEventList_complete (d : ℕ) {I : Type*} (rows : List I) (h : ∀ i, i ∈ rows) :
    ∀ r : FMRows d I, r ∈ fmEventList d rows := by
  induction d generalizing I with
  | zero => exact h
  | succ d ih => exact ih (fmRowList rows) (fmRowList_complete rows h)

theorem fmEventList_length_bound (d : ℕ) {I : Type*} (rows : List I) :
    (fmEventList d rows).length + 1 ≤ (rows.length + 1)^(2^d) := by
  induction d generalizing I with
  | zero => simp [fmEventList]
  | succ d ih =>
    calc
      _ ≤ ((fmRowList rows).length+1)^(2^d) := ih _
      _ ≤ ((rows.length+1)^2)^(2^d) := by
        apply Nat.pow_le_pow_left
        simp only [fmRowList,List.length_append,List.length_map]
        simp only [List.product,List.length_flatMap,List.length_map,List.map_const',
          List.sum_replicate,nsmul_eq_mul]
        nlinarith
      _ = _ := by rw [← pow_mul,pow_succ]; congr 1; omega

def listedArrangementPoints {J : Type*} (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) : Finset (Fin 3 → ℚ) :=
  rationalArrangementPoints (fun i => A (rows.getD i fallback))
    (fun i => b (rows.getD i fallback)) rows.length

theorem listedArrangementPoints_cover {J : Type*} (rows : List J) (fallback : J)
    (hrows : ∀ j, j ∈ rows) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : ∀ j k, f j (spatialBasis k) = (A j k : ℝ))
    (x : Point3) : ∃ q ∈ listedArrangementPoints rows fallback A b,
      ∀ j, affineSign (affineValue (f j) (b j) (vectorPoint (fun k => (q k : ℝ)))) =
        affineSign (affineValue (f j) (b j) x) := by
  obtain ⟨q,hq,h⟩ := rationalArrangementPoints_cover
    (fun i => A (rows.getD i fallback)) (fun i => b (rows.getD i fallback))
    (fun i => f (rows.getD i fallback)) (fun i k => hf _ k) rows.length x
  refine ⟨q,hq,fun j => ?_⟩
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hrows j)
  have hg : rows.getD i fallback = j := by simp [List.getElem?_eq_getElem,hi,he]
  simpa only [hg] using h ⟨i,hi⟩

theorem listedArrangementPoints_card {J : Type*} (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : ∀ j k, f j (spatialBasis k) = (A j k : ℝ)) :
    (listedArrangementPoints rows fallback A b).card ≤ 4*(2*rows.length+1)^3 :=
  rationalArrangementPoints_card _ _ (fun i => f (rows.getD i fallback))
    (fun _ k => hf _ k) rows.length

def rationalSign (r : ℚ) : AffineSign :=
  if r < 0 then .negative else if r = 0 then .zero else .positive

theorem rationalSign_cast (r : ℚ) : rationalSign r = affineSign (r : ℝ) := by
  simp [rationalSign,affineSign]

def rationalLabelAt {J : Type*} (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (q : Fin 3 → ℚ) : J → AffineSign :=
  fun j => rationalSign ((∑ k, A j k*q k)+b j)

theorem rationalLabelAt_holds {J : Type*} (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (q : Fin 3 → ℚ) : vectorPoint (fun k => (q k : ℝ)) ∈
      affineCell f (fun j => (b j : ℝ)) (rationalLabelAt A b q) := by
  intro j
  rw [AffineSign.holds_iff]
  simpa [rationalLabelAt,affineValue,spatialMatrix_apply,hf] using
    (rationalSign_cast ((∑ k, A j k*q k)+b j)).symm

/-- Return labels on the original row type, even when the supplied list has
duplicate entries. Computing signs at the returned points avoids an inverse
indexing choice. -/
def listedArrangementLabels {J : Type*} [Fintype J] (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) : Finset (J → AffineSign) :=
  (listedArrangementPoints rows fallback A b).image (rationalLabelAt A b)

theorem listedArrangementLabels_correct {J : Type*} [Fintype J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (σ : J → AffineSign) :
    σ ∈ listedArrangementLabels rows fallback A b ↔
      (affineCell f (fun j => (b j : ℝ)) σ).Nonempty := by
  constructor
  · intro h
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨_,rationalLabelAt_holds A b f hf q⟩
  · rintro ⟨x,hx⟩
    obtain ⟨q,hq,h⟩ := listedArrangementPoints_cover rows fallback hrows A b f
      (fun j k => congrFun (congrFun hf j) k) x
    refine Finset.mem_image.mpr ⟨q,hq,?_⟩
    funext j
    exact ((AffineSign.holds_iff _ _).mp (rationalLabelAt_holds A b f hf q j)).symm.trans
      ((h j).trans ((AffineSign.holds_iff _ _).mp (hx j)))

theorem listedArrangementLabels_card {J : Type*} [Fintype J]
    (rows : List J) (fallback : J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    (listedArrangementLabels rows fallback A b).card ≤ 4*(2*rows.length+1)^3 :=
  Finset.card_image_le.trans (listedArrangementPoints_card rows fallback A b f
    (fun j k => congrFun (congrFun hf j) k))

theorem rationalArrangementLabels_feasible (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ)
    (m : ℕ) (σ : Fin m → AffineSign) (h : σ ∈ rationalArrangementLabels A b m) :
    rationalSignFeasible (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) σ = true := by
  cases m with
  | zero =>
    exact (rationalSignFeasible_correct _ _ _).mpr ⟨0,fun j => Fin.elim0 j⟩
  | succ m => exact (Finset.mem_filter.mp h).2

theorem rationalSignPoint_label {J : Type*} [Fintype J]
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (σ : J → AffineSign)
    (h : rationalSignFeasible A b σ = true) :
    rationalLabelAt A b (rationalSignPoint A b σ) = σ := by
  funext j
  have hj := (AffineSign.holds_iff _ _).mp (rationalSignPoint_correct A b σ h j)
  simpa only [rationalLabelAt,rationalSign_cast,Rat.cast_add,Rat.cast_sum,Rat.cast_mul] using hj

theorem rationalArrangementPoints_unique (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ) (m : ℕ)
    (q q' : Fin 3 → ℚ) (hq : q ∈ rationalArrangementPoints A b m)
    (hq' : q' ∈ rationalArrangementPoints A b m)
    (h : rationalLabelAt (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) q =
      rationalLabelAt (fun j : Fin m => A j.val) (fun j : Fin m => b j.val) q') : q = q' := by
  obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hq
  obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hq'
  have hs := rationalSignPoint_label _ _ σ (rationalArrangementLabels_feasible A b m σ hσ)
  have ht := rationalSignPoint_label _ _ τ (rationalArrangementLabels_feasible A b m τ hτ)
  rw [hs,ht] at h
  rw [h]

theorem listedArrangementPoints_unique {J : Type*} (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (q q' : Fin 3 → ℚ)
    (hq : q ∈ listedArrangementPoints rows fallback A b)
    (hq' : q' ∈ listedArrangementPoints rows fallback A b)
    (h : rationalLabelAt A b q = rationalLabelAt A b q') : q = q' := by
  apply rationalArrangementPoints_unique _ _ rows.length q q' hq hq'
  funext j
  exact congrFun h (rows.getD j.val fallback)

noncomputable def rationalSpatialForms {J : Type*} (A : Matrix J (Fin 3) ℚ) :
    J → Point3 →L[ℝ] ℝ := fun j => ∑ k, (A j k : ℝ) • coordinate3 k

theorem rationalSpatialForms_matrix {J : Type*} (A : Matrix J (Fin 3) ℚ) :
    spatialMatrix (rationalSpatialForms A) = fun j k => (A j k : ℝ) := by
  ext j k
  fin_cases k <;> simp [spatialMatrix,rationalSpatialForms,Fin.sum_univ_succ,spatialBasis,coordinate3]

theorem listedArrangementPoints_existsUnique {J : Type*}
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (a : Fin 3 → ℚ) :
    ∃! q, q ∈ listedArrangementPoints rows fallback A b ∧
      rationalLabelAt A b q = rationalLabelAt A b a := by
  let f := rationalSpatialForms A
  have hf := rationalSpatialForms_matrix A
  obtain ⟨q,hq,h⟩ := listedArrangementPoints_cover rows fallback hrows A b f
    (fun j k => congrFun (congrFun hf j) k) (vectorPoint (fun k => (a k : ℝ)))
  have he : rationalLabelAt A b q = rationalLabelAt A b a := by
    funext j
    exact ((AffineSign.holds_iff _ _).mp (rationalLabelAt_holds A b f hf q j)).symm.trans
      ((h j).trans ((AffineSign.holds_iff _ _).mp (rationalLabelAt_holds A b f hf a j)))
  refine ⟨q,⟨hq,he⟩,fun q' hq' => ?_⟩
  exact listedArrangementPoints_unique rows fallback A b q' q hq'.1 hq (hq'.2.trans he.symm)

/-- Computable finite unique search. Finset.choose here uses a decidable
predicate and a proved unique witness; it is not Classical.choose. -/
def listedParameterLookup {J : Type*} [Fintype J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (a : Fin 3 → ℚ) : Fin 3 → ℚ :=
  Finset.choose (fun q => rationalLabelAt A b q = rationalLabelAt A b a)
    (listedArrangementPoints rows fallback A b)
    (listedArrangementPoints_existsUnique rows fallback hrows A b a)

theorem listedParameterLookup_spec {J : Type*} [Fintype J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (a : Fin 3 → ℚ) :
    listedParameterLookup rows fallback hrows A b a ∈ listedArrangementPoints rows fallback A b ∧
      rationalLabelAt A b (listedParameterLookup rows fallback hrows A b a) = rationalLabelAt A b a :=
  Finset.choose_spec _ _ _

end SmallCover
