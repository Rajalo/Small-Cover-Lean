import SmallCover.GridLocalization

/-! Section 2. Sharpening the closed-grid charge from 27 to 8 without
discarding boundary points of the final demand. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft

def cells8 (a : Point3) : Finset Grid3 :=
  (Finset.Icc ⌊a.1⌋ (⌊a.1⌋+1)).product
    ((Finset.Icc ⌊a.2.1⌋ (⌊a.2.1⌋+1)).product (Finset.Icc ⌊a.2.2⌋ (⌊a.2.2⌋+1)))

theorem cells8_card (a : Point3) : (cells8 a).card = 8 := by
  have h (i : ℤ) : (Finset.Icc i (i+1)).card = 2 := by rw [Int.card_Icc]; omega
  simp [cells8,h]

theorem axis8 {a x : ℝ} {z : ℤ} (ha : a ≤ x) (ha' : x ≤ a+1)
    (hz : (z : ℝ) < x) (hz' : x < (z : ℝ)+1) : z ∈ Finset.Icc ⌊a⌋ (⌊a⌋+1) := by
  have h : ⌊a⌋ < z + 1 := Int.floor_lt.mpr (by push_cast; linarith)
  have h' : z < ⌊a⌋ + 2 := by
    have h'' : (z : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith [Int.lt_floor_add_one a]
    exact_mod_cast h''
  exact Finset.mem_Icc.mpr (by omega)

theorem mem_cells8 {a x : Point3} {z : Grid3} (ha : x ∈ unitCube a)
    (hz : x ∈ interior (unitCube (gridCorner z))) : z ∈ cells8 a := by
  have he (v : Point3) : unitCube v = Set.Icc v.1 (v.1+1) ×ˢ
      (Set.Icc v.2.1 (v.2.1+1) ×ˢ Set.Icc v.2.2 (v.2.2+1)) := by
    ext p
    simp only [unitCube, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc, and_assoc]
  rw [he, interior_prod_eq, interior_prod_eq, interior_Icc, interior_Icc, interior_Icc] at hz
  rcases ha with ⟨a1,a2,a3,a4,a5,a6⟩
  exact Finset.mem_product.mpr ⟨axis8 a1 a2 hz.1.1 hz.1.2, Finset.mem_product.mpr
    ⟨axis8 a3 a4 hz.2.1.1 hz.2.1.2, axis8 a5 a6 hz.2.2.1 hz.2.2.2⟩⟩

variable {I : Type*} [DecidableEq I]
omit [DecidableEq I] in
theorem local8 (P : Set Point3) (piece : I → Set Point3) (corner : I → Point3)
    (O : Finset I) (closed : ∀ i ∈ O, IsClosed (piece i))
    (small : ∀ i ∈ O, piece i ⊆ unitCube (corner i))
    (hc : Covers (fun i x => x ∈ piece i) P O) (z : Grid3) :
    Covers (fun i x => x ∈ piece i) (gridDemand P z)
      (O.filter fun i => z ∈ cells8 (corner i)) := by
  let R := O.filter fun i => z ∈ cells8 (corner i)
  have hclosed : IsClosed (⋃ i ∈ R, piece i) := isClosed_biUnion_finset
    fun i hi => closed i (Finset.mem_filter.mp hi).1
  have hsub : interior P ∩ interior (unitCube (gridCorner z)) ⊆ ⋃ i ∈ R, piece i := by
    rintro x ⟨hx,hz⟩
    obtain ⟨i,hi,hit⟩ := hc x (interior_subset hx)
    exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr
      ⟨hi,mem_cells8 (small i hi hit) hz⟩,hit⟩
  intro x hx
  simpa only [R, Set.mem_iUnion, exists_prop] using closure_minimal hsub hclosed hx

omit [DecidableEq I] in
theorem charge8 (Z : Finset Grid3) (O : Finset I) (a : I → Point3) :
    (∑ z ∈ Z, (O.filter fun i => z ∈ cells8 (a i)).card) ≤ 8 * O.card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _i ∈ O, 8 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.card_filter, ← cells8_card (a i)]
      exact Finset.card_le_card fun z hz => (Finset.mem_filter.mp hz).2
    _ = _ := by simp [Nat.mul_comm]

theorem occupied8 (P : Set Point3) (piece : I → Set Point3) (a : I → Point3)
    (O : Finset I) (small : ∀ i ∈ O, piece i ⊆ unitCube (a i))
    (hc : Covers (fun i x => x ∈ piece i) P O) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid P) ∧ Z.card ≤ 8 * O.card := by
  let Z := (occupiedGrid_finite_of_cover P piece a O hc small).toFinset
  refine ⟨Z,fun _ => Set.Finite.mem_toFinset _, ?_⟩
  calc
    Z.card ≤ (O.biUnion fun i => cells8 (a i)).card := by
      apply Finset.card_le_card
      intro z hz
      obtain ⟨x,hx,hz'⟩ := (Set.Finite.mem_toFinset _).mp hz
      obtain ⟨i,hi,hit⟩ := hc x (interior_subset hx)
      exact Finset.mem_biUnion.mpr ⟨i,hi,mem_cells8 (small i hi hit) hz'⟩
    _ ≤ ∑ i ∈ O, (cells8 (a i)).card := Finset.card_biUnion_le
    _ = _ := by simp [cells8_card,Nat.mul_comm]

theorem cells8_meet {a : Point3} {z : Grid3} (hz : z ∈ cells8 a) : MeetsGrid a z := by
  have step {u : ℝ} {i : ℤ} (hi : i ∈ Finset.Icc ⌊u⌋ (⌊u⌋+1)) :
      ∃ t : ℝ, u ≤ t ∧ t ≤ u+1 ∧ (i : ℝ) ≤ t ∧ t ≤ (i : ℝ)+1 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hi
    rcases (show i = ⌊u⌋ ∨ i = ⌊u⌋+1 by omega) with rfl|rfl
    · exact ⟨u,le_rfl,by linarith,Int.floor_le _,(Int.lt_floor_add_one _).le⟩
    · refine ⟨u+1,by linarith,le_rfl,?_,?_⟩ <;> push_cast <;>
        linarith [Int.floor_le u,Int.lt_floor_add_one u]
  obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
  obtain ⟨h₂,h₃⟩ := Finset.mem_product.mp h₂
  obtain ⟨x,a₁,a₂,b₁,b₂⟩ := step h₁
  obtain ⟨y,a₃,a₄,b₃,b₄⟩ := step h₂
  obtain ⟨w,a₅,a₆,b₅,b₆⟩ := step h₃
  exact ⟨(x,y,w),⟨a₁,a₂,a₃,a₄,a₅,a₆⟩,⟨b₁,b₂,b₃,b₄,b₅,b₆⟩⟩
end SmallCover.Draft
