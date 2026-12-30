import SmallCover.RationalPieceDecoder
import SmallCover.AffineCoverVerifier
import Mathlib.Data.List.FinRange

/-! Decide the validity of a component label using only computed realized
cells and finite sign-face tests. The supplied Boolean input predicate is
evaluated explicitly; it is not assumed to have unit cost. -/
namespace SmallCover

theorem signRegion_mem_of_cell {J : Type*} (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (inside : (J → AffineSign) → Prop) (σ : J → AffineSign) {x : Point3}
    (hx : x ∈ affineCell f b σ) : x ∈ signRegion f b inside ↔ inside σ := by
  have he : (fun j => affineSign (affineValue (f j) (b j) x)) = σ :=
    funext fun j => (AffineSign.holds_iff _ _).mp (hx j)
  change inside _ ↔ inside σ
  rw [he]

theorem affine_interior_cofaces {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (inside : (J → AffineSign) → Prop)
    (σ : J → AffineSign) {x : Point3} (hx : x ∈ affineCell f b σ) :
    x ∈ interior (signRegion f b inside) ↔
      ∀ τ, (affineCell f b τ).Nonempty → SignFace σ τ → inside τ := by
  classical
  let D := affineCellSystem f b
  let c : RealizedAffineCell f b := ⟨σ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx⟩⟩
  let P := signRegion f b inside
  have hP : Cellwise D.region P := fun τ h => signRegion_cellwise f b inside τ.val h
  have hx' : x ∈ D.region c := hx
  have hc := D.mem_closure_cellwise Pᶜ hP.compl hx'
  have hi : x ∈ interior P ↔ ¬x ∈ closure Pᶜ := by simp only [closure_compl,Set.mem_compl_iff,not_not]
  change x ∈ interior P ↔ _
  rw [hi,hc]
  constructor
  · intro h τ hτ hf
    by_contra hn
    obtain ⟨y,hy⟩ := hτ
    let d : RealizedAffineCell f b := ⟨τ,Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,hy⟩⟩
    have hyP : y ∈ Pᶜ := fun hp => hn ((signRegion_mem_of_cell f b inside τ hy).mp hp)
    exact h ⟨d,⟨y,hy,hyP⟩,
      (affineCell_subset_closure_iff_signFace f b τ σ ⟨y,hy⟩ ⟨x,hx⟩).mpr hf⟩
  · intro h ⟨d,⟨y,hy,hyP⟩,hf⟩
    have hin := h d.val ⟨y,hy⟩
      ((affineCell_subset_closure_iff_signFace f b d.val σ ⟨y,hy⟩ ⟨x,hx⟩).mp hf)
    exact hyP ((signRegion_mem_of_cell f b inside d.val hy).mpr hin)

def rationalFaceFlag {J : Type*} [Fintype J] (σ τ : J → AffineSign) : Bool :=
  decide (∀ j, σ j = .zero ∨ σ j = τ j)

def listedInteriorFlag {J : Type*} [Fintype J] (rows : List J) (fallback : J)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (inside : (J → AffineSign) → Bool)
    (σ : J → AffineSign) : Bool :=
  decide (∀ τ : ↥(listedArrangementLabels rows fallback A b),
    rationalFaceFlag σ τ.val = true → inside τ.val = true)

theorem listedInteriorFlag_correct {J : Type*} [Fintype J] [DecidableEq J]
    (rows : List J) (fallback : J) (hrows : ∀ j, j ∈ rows)
    (A : Matrix J (Fin 3) ℚ) (b : J → ℚ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (inside : (J → AffineSign) → Bool)
    (σ : J → AffineSign) {x : Point3} (hx : x ∈ affineCell f (fun j => (b j : ℝ)) σ) :
    listedInteriorFlag rows fallback A b inside σ = true ↔
      x ∈ interior (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) := by
  rw [listedInteriorFlag,decide_eq_true_eq,affine_interior_cofaces f _ _ σ hx]
  constructor
  · intro h τ hτ hs
    exact h ⟨τ,(listedArrangementLabels_correct rows fallback hrows A b f hf τ).mpr hτ⟩
      (by simpa [rationalFaceFlag,SignFace] using hs)
  · intro h τ hs
    exact h τ.val ((listedArrangementLabels_correct rows fallback hrows A b f hf τ.val).mp τ.property)
      (by simpa [rationalFaceFlag,SignFace] using hs)

def rationalPieceRows (n : ℕ) : List (Fin n ⊕ (Fin 3 × Bool)) :=
  (List.finRange n).map Sum.inl ++ ((List.finRange 3).product [false,true]).map Sum.inr

theorem rationalPieceRows_complete (n : ℕ) : ∀ j : Fin n ⊕ (Fin 3 × Bool), j ∈ rationalPieceRows n := by
  intro r
  rcases r with j | ⟨j,s⟩
  · simp [rationalPieceRows]
  · cases s <;> simp [rationalPieceRows,List.product]

theorem rationalPieceRows_length (n : ℕ) : (rationalPieceRows n).length = n+6 := by
  simp [rationalPieceRows,List.product,List.length_flatMap]

def rationalPieceCubeFlag {n : ℕ} (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) : Bool :=
  decide (∀ j : Fin 3 × Bool, σ (.inr j) ≠ .negative)

def rationalPieceInteriorFlag {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) : Bool :=
  listedInteriorFlag (rationalPieceRows n) (.inr (0,false))
    (rationalPieceMatrix A) (rationalPieceOffsets b a) (fun τ => inside (fun j => τ (.inl j))) σ

def rationalPieceValidFlag {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) : Bool :=
  rationalSignFeasible (rationalPieceMatrix A) (rationalPieceOffsets b a) σ &&
    rationalPieceCubeFlag σ && rationalPieceInteriorFlag A b a inside σ

theorem rationalPieceInteriorFlag_correct {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) {x : Point3}
    (hx : x ∈ affineCell (piecePlanes f)
      (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ) :
    rationalPieceInteriorFlag A b a inside σ = true ↔
      x ∈ interior (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) := by
  have h := listedInteriorFlag_correct (rationalPieceRows n) (.inr (0,false))
    (rationalPieceRows_complete n) (rationalPieceMatrix A) (rationalPieceOffsets b a)
    (piecePlanes f) (rationalPieceMatrix_matches A f hf)
    (fun τ => inside (fun j => τ (.inl j))) σ
    (by simpa only [rationalPieceOffsets_matches] using hx)
  rw [← rationalPieceOffsets_matches] at h
  exact h

theorem rationalPieceCubeFlag_correct {n : ℕ}
    (f : Fin n → Point3 →L[ℝ] ℝ) (b : Fin n → ℝ) (a : Point3)
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) {x : Point3}
    (hx : x ∈ affineCell (piecePlanes f) (pieceOffsets b a) σ) :
    rationalPieceCubeFlag σ = true ↔ x ∈ unitCube a := by
  rw [rationalPieceCubeFlag,decide_eq_true_eq,unitCube_iff_affine]
  exact forall_congr' fun j => AffineSign.nonnegative_iff (hx (.inr j))

theorem rationalPieceValidFlag_correct {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) :
    rationalPieceValidFlag A b a inside σ = true ↔
      (affineCell (piecePlanes f)
        (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ ∩
        (interior (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) ∩
          unitCube (vectorPoint (fun k => (a k : ℝ))))).Nonempty := by
  have he : rationalSignFeasible (rationalPieceMatrix A) (rationalPieceOffsets b a) σ = true ↔
      (affineCell (piecePlanes f)
        (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ).Nonempty := by
    rw [rationalPieceOffsets_matches]
    exact rationalSignFeasible_spatial _ _ _ (rationalPieceMatrix_matches A f hf) σ
  simp only [rationalPieceValidFlag,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hs,hc⟩,hi⟩
    obtain ⟨x,hx⟩ := he.mp hs
    exact ⟨x,hx,(rationalPieceInteriorFlag_correct A b a inside f hf σ hx).mp hi,
      (rationalPieceCubeFlag_correct f _ _ σ hx).mp hc⟩
  · rintro ⟨x,hx,hi,hc⟩
    exact ⟨⟨he.mpr ⟨x,hx⟩,(rationalPieceCubeFlag_correct f _ _ σ hx).mpr hc⟩,
      (rationalPieceInteriorFlag_correct A b a inside f hf σ hx).mpr hi⟩

def rationalActiveLabels {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool) :
    Finset (Fin n ⊕ (Fin 3 × Bool) → AffineSign) :=
  (listedArrangementLabels (rationalPieceRows n) (.inr (0,false))
    (rationalPieceMatrix A) (rationalPieceOffsets b a)).filter
      (fun σ => rationalPieceValidFlag A b a inside σ = true)

theorem rationalActiveLabels_correct {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (σ : Fin n ⊕ (Fin 3 × Bool) → AffineSign) :
    σ ∈ rationalActiveLabels A b a inside ↔
      (affineCell (piecePlanes f)
        (pieceOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (a k : ℝ)))) σ ∩
        (interior (signRegion f (fun j => (b j : ℝ)) (fun τ => inside τ = true)) ∩
          unitCube (vectorPoint (fun k => (a k : ℝ))))).Nonempty := by
  rw [rationalActiveLabels,Finset.mem_filter]
  constructor
  · exact fun h => (rationalPieceValidFlag_correct A b a inside f hf σ).mp h.2
  · intro h
    refine ⟨?_,(rationalPieceValidFlag_correct A b a inside f hf σ).mpr h⟩
    apply (listedArrangementLabels_correct (rationalPieceRows n) (.inr (0,false))
      (rationalPieceRows_complete n) (rationalPieceMatrix A) (rationalPieceOffsets b a)
      (piecePlanes f) (rationalPieceMatrix_matches A f hf) σ).mpr
    obtain ⟨x,hx,_⟩ := h
    exact ⟨x,by simpa only [rationalPieceOffsets_matches] using hx⟩

theorem rationalActiveLabels_card {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (a : Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    (rationalActiveLabels A b a inside).card ≤ 32*(n+7)^3 := by
  have h := listedArrangementLabels_card (rationalPieceRows n) (.inr (0,false))
    (rationalPieceMatrix A) (rationalPieceOffsets b a)
    (piecePlanes f) (rationalPieceMatrix_matches A f hf)
  apply (Finset.card_filter_le _ _).trans (h.trans ?_)
  rw [rationalPieceRows_length]
  calc
    _ ≤ 4*(2*(n+7))^3 := by gcongr; omega
    _ = _ := by ring

end SmallCover
