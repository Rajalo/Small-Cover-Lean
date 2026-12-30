import SmallCover.RationalActiveCells

/-! A cell system indexed by the rational points actually enumerated by the
arrangement program. All computational indices, face tests, and anchor lookups
use rational data. The real cell system occurs only in correctness proofs. -/
namespace SmallCover

abbrev ListedPointCell {J : Type*} (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) :=
  ↥(listedArrangementPoints rows fallback A b)

def listedPointLabel {J : Type*} {rows : List J} {fallback : J}
    {A : Matrix J (Fin 3) ℚ} {b : J → ℚ} (q : ListedPointCell rows fallback A b) : J → AffineSign :=
  rationalLabelAt A b q.val

def listedPointFace {J : Type*} [Fintype J] {rows : List J} {fallback : J}
    {A : Matrix J (Fin 3) ℚ} {b : J → ℚ}
    (q r : ListedPointCell rows fallback A b) : Bool :=
  rationalFaceFlag (listedPointLabel q) (listedPointLabel r)

def listedPointAnchor {J : Type*} [Fintype J] (rows : List J) (fallback : J)
    (hrows : ∀ j, j ∈ rows) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (x : Fin 3 → ℚ) :
    ListedPointCell rows fallback A b :=
  ⟨listedParameterLookup rows fallback hrows A b x,(listedParameterLookup_spec _ _ _ _ _ _).1⟩

noncomputable def listedPointSystem {J : Type*} [Fintype J] [DecidableEq J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    CellSystem Point3 (ListedPointCell rows fallback A b) where
  region q := affineCell f (fun j => (b j : ℝ)) (listedPointLabel q)
  nonempty q := ⟨_,rationalLabelAt_holds A b f hf q.val⟩
  preconnected q := affineCell_preconnected _ _ _
  cover x := by
    obtain ⟨q,hq,h⟩ := listedArrangementPoints_cover rows fallback hrows A b f
      (fun j k => congrFun (congrFun hf j) k) x
    refine ⟨⟨q,hq⟩,fun j => ?_⟩
    have he := (AffineSign.holds_iff _ _).mp (rationalLabelAt_holds A b f hf q j)
    exact (AffineSign.holds_iff _ _).mpr ((h j).symm.trans he)
  frontier q r h := affineCell_closure_cellwise _ _ (listedPointLabel q) (listedPointLabel r) h

theorem listedPointFace_correct {J : Type*} [Fintype J] [DecidableEq J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (q r : ListedPointCell rows fallback A b) :
    listedPointFace q r = true ↔
      (listedPointSystem rows fallback hrows A b f hf).region q ⊆
        closure ((listedPointSystem rows fallback hrows A b f hf).region r) := by
  have he := affineCell_subset_closure_iff_signFace f (fun j => (b j : ℝ))
    (listedPointLabel r) (listedPointLabel q)
    ⟨_,rationalLabelAt_holds A b f hf r.val⟩ ⟨_,rationalLabelAt_holds A b f hf q.val⟩
  simpa only [listedPointFace,rationalFaceFlag,decide_eq_true_eq,SignFace] using he.symm

theorem listedPointAnchor_mem {J : Type*} [Fintype J] [DecidableEq J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (x : Fin 3 → ℚ) :
    vectorPoint (fun k => (x k : ℝ)) ∈ (listedPointSystem rows fallback hrows A b f hf).region
      (listedPointAnchor rows fallback hrows A b x) := by
  change _ ∈ affineCell f (fun j => (b j : ℝ))
    (rationalLabelAt A b (listedParameterLookup rows fallback hrows A b x))
  rw [(listedParameterLookup_spec rows fallback hrows A b x).2]
  exact rationalLabelAt_holds A b f hf x

theorem CellFlags.componentClosure_at_base {C : Type*} [Fintype C] [DecidableEq C]
    (D : CellSystem Point3 C) (face : C → C → Bool)
    (hface : ∀ i j, face i j = true ↔ D.region i ⊆ _root_.closure (D.region j))
    (A : Set Point3) (hA : Cellwise D.region A) (active : C → Bool)
    (hactive : ∀ i x, x ∈ D.region i → (active i = true ↔ x ∈ A))
    (start : C) (base : Point3) (hbase : base ∈ A) (hstart : base ∈ D.region start)
    (i : C) (x : Point3) (hx : x ∈ D.region i) :
    componentClosure face active start i = true ↔
      x ∈ _root_.closure (connectedComponentIn A base) := by
  have hs := (hactive start base hstart).mpr hbase
  have hc := componentClosure_correct D face hface A hA active hactive hs hx
  have hm := (D.preconnected start).subset_connectedComponentIn
    (D.base_mem start) (hA start ⟨base,hstart,hbase⟩) hstart
  rw [connectedComponentIn_eq hm] at hc
  exact hc

end SmallCover
