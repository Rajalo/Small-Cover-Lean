import SmallCover.CodeSearchHistory

/-! Under the fixed-word coordinate hypothesis, even a bounding-box grid scan
has polynomial size in v+p. This is different from the unrestricted-coordinate
model. The geometric input bridge must supply the displayed bounding box. -/
namespace SmallCover

def gridSearchBox (B : ℕ) : Finset Grid3 :=
  (Finset.Icc (-(B : ℤ)-1) B).product
    ((Finset.Icc (-(B : ℤ)-1) B).product (Finset.Icc (-(B : ℤ)-1) B))

theorem gridSearchBox_card (B : ℕ) : (gridSearchBox B).card = (2*B+2)^3 := by
  have h : (Finset.Icc (-(B : ℤ)-1) B).card = 2*B+2 := by
    rw [Int.card_Icc]
    omega
  simp only [gridSearchBox,Finset.product_eq_sprod,Finset.card_product,h]
  ring

theorem occupiedGrid_subset_searchBox (P : Set Point3) (B : ℕ)
    (hP : ∀ x ∈ P, |x.1| ≤ (B : ℝ) ∧ |x.2.1| ≤ (B : ℝ) ∧ |x.2.2| ≤ (B : ℝ)) :
    occupiedGrid P ⊆ (gridSearchBox B : Set Grid3) := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := hz
  have hp := hP x (interior_subset hx)
  have hc : x ∈ unitCube (gridCorner z) := interior_subset hz
  have hcoord (u : ℝ) (j : ℤ) (hu : |u| ≤ (B : ℝ))
      (hj : (j : ℝ) ≤ u ∧ u ≤ (j : ℝ)+1) : -(B : ℤ)-1 ≤ j ∧ j ≤ B := by
    have h := abs_le.mp hu
    constructor
    · exact_mod_cast (show -(B : ℝ)-1 ≤ (j : ℝ) by linarith)
    · exact_mod_cast (show (j : ℝ) ≤ (B : ℝ) by linarith)
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hcoord _ _ hp.1 ⟨hc.1,hc.2.1⟩),
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hcoord _ _ hp.2.1 ⟨hc.2.2.1,hc.2.2.2.1⟩),
      Finset.mem_Icc.mpr (hcoord _ _ hp.2.2 ⟨hc.2.2.2.2.1,hc.2.2.2.2.2⟩)⟩⟩

theorem word_coordinate_bound (v p c : ℕ) :
    2^(c*ramWordWidth v p) ≤ (2*(v+p+2))^c := by
  have hp := (ticket_power_bounds (v+p+2) (by omega)).2.le
  rw [Nat.mul_comm c, pow_mul]
  exact Nat.pow_le_pow_left hp c

theorem word_grid_scan_bound (v p c : ℕ) :
    (gridSearchBox (2^(c*ramWordWidth v p))).card ≤ (2*(2*(v+p+2))^c+2)^3 := by
  rw [gridSearchBox_card]
  have h := word_coordinate_bound v p c
  gcongr

def rationalOccupiedFlag {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (grid : Fin 3 → ℚ) : Bool :=
  (RationalVerifier.run A b grid (Fin.elim0 : Fin 0 → Fin 3 → ℚ) Fin.elim0 inside).isSome

theorem rationalOccupiedFlag_correct {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (grid : Fin 3 → ℚ)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    rationalOccupiedFlag A b inside grid = true ↔
      (interior (RationalInputRegion b inside f) ∩
        interior (unitCube (vectorPoint (fun k => (grid k : ℝ))))).Nonempty := by
  have hv := RationalVerifier.run_none_iff A b grid (Fin.elim0 : Fin 0 → Fin 3 → ℚ)
    Fin.elim0 inside f hf (fun i => Fin.elim0 i)
  rw [rationalOccupiedFlag,Option.isSome_iff_ne_none]
  constructor
  · intro hn
    by_contra he
    have hempty := Set.not_nonempty_iff_eq_empty.mp he
    apply hn
    apply hv.mpr
    intro x hx
    rw [hempty,closure_empty] at hx
    exact hx.elim
  · rintro ⟨x,hx⟩ hr
    obtain ⟨i,_⟩ := hv.mp hr x (subset_closure hx)
    exact Fin.elim0 i

def rationalGridCorner (z : Grid3) : Fin 3 → ℚ := ![z.1,z.2.1,z.2.2]

theorem rationalGridCorner_cast (z : Grid3) :
    vectorPoint (fun k => (rationalGridCorner z k : ℝ)) = gridCorner z := by
  simp [vectorPoint,rationalGridCorner,gridCorner]

def computedOccupiedGrid {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (B : ℕ) : Finset Grid3 :=
  (gridSearchBox B).filter (fun z => rationalOccupiedFlag A b inside (rationalGridCorner z) = true)

theorem computedOccupiedGrid_correct {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (B : ℕ)
    (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))
    (hP : ∀ x ∈ RationalInputRegion b inside f,
      |x.1| ≤ (B : ℝ) ∧ |x.2.1| ≤ (B : ℝ) ∧ |x.2.2| ≤ (B : ℝ)) (z : Grid3) :
    z ∈ computedOccupiedGrid A b inside B ↔ z ∈ occupiedGrid (RationalInputRegion b inside f) := by
  rw [computedOccupiedGrid,Finset.mem_filter,rationalOccupiedFlag_correct A b inside _ f hf,
    rationalGridCorner_cast]
  change (z ∈ gridSearchBox B ∧ z ∈ occupiedGrid (RationalInputRegion b inside f)) ↔ _
  exact ⟨And.right,fun hz => ⟨occupiedGrid_subset_searchBox _ B hP hz,hz⟩⟩

theorem computedOccupiedGrid_word_bound {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (v p c : ℕ) :
    (computedOccupiedGrid A b inside (2^(c*ramWordWidth v p))).card ≤ (2*(2*(v+p+2))^c+2)^3 :=
  (Finset.card_filter_le _ _).trans (word_grid_scan_bound v p c)

end SmallCover
