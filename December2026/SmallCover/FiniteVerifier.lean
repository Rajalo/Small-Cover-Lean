import SmallCover.MovingCover
import SmallCover.GridLocalization
import SmallCover.Resampling

/-! Exact verification of a proposed finite cover using its own arrangement.
This is an adaptive verification set, not a fixed discretization of P. All
dimensions of cells are retained. The selected representatives below are
classical; the finite incidence formulas are separated from witness selection. -/
noncomputable section
open scoped Classical

namespace SmallCover
namespace CellSystem

variable {X Cell I : Type*} [TopologicalSpace X] [Fintype Cell] [Fintype I]

def missedCells (D : CellSystem X Cell) (U : Set X) (piece : I → Set X) : Finset Cell :=
  Finset.univ.filter (fun i => D.base i ∈ U ∧ ∀ c, D.base i ∉ piece c)

theorem missedCells_empty_iff (D : CellSystem X Cell) (U : Set X)
    (hU : Cellwise D.region U) (piece : I → Set X)
    (hpiece : ∀ c, Cellwise D.region (piece c)) :
    D.missedCells U piece = ∅ ↔ ∀ x ∈ U, ∃ c, x ∈ piece c := by
  constructor
  · intro he x hx
    obtain ⟨i,hi⟩ := D.cover x
    have hbaseU := hU i ⟨x,hi,hx⟩ (D.base_mem i)
    have hhit : ∃ c, D.base i ∈ piece c := by
      by_contra hn
      have hm : i ∈ D.missedCells U piece := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hbaseU,not_exists.mp hn⟩
      rw [he] at hm
      exact Finset.not_mem_empty _ hm
    obtain ⟨c,hc⟩ := hhit
    exact ⟨c,hpiece c i ⟨D.base i,D.base_mem i,hc⟩ hi⟩
  · intro hc
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨_,hU,hm⟩ := Finset.mem_filter.mp hi
    obtain ⟨c,hc⟩ := hc (D.base i) hU
    exact hm c hc

theorem missedCells_witness (D : CellSystem X Cell) (U : Set X) (piece : I → Set X)
    {i : Cell} (hi : i ∈ D.missedCells U piece) :
    D.base i ∈ U ∧ ∀ c, D.base i ∉ piece c := (Finset.mem_filter.mp hi).2

def verificationPoints (D : CellSystem X Cell) (U : Set X) : Finset X :=
  (Finset.univ.filter (fun i => D.base i ∈ U)).image D.base

theorem verificationPoints_subset (D : CellSystem X Cell) (U : Set X) :
    (D.verificationPoints U : Set X) ⊆ U := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  exact (Finset.mem_filter.mp hi).2

theorem verificationPoints_card (D : CellSystem X Cell) (U : Set X) :
    (D.verificationPoints U).card ≤ Fintype.card Cell :=
  Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

omit [Fintype I] in
theorem verificationPoints_complete (D : CellSystem X Cell) (U : Set X)
    (hU : Cellwise D.region U) (piece : I → Set X)
    (hpiece : ∀ c, Cellwise D.region (piece c)) :
    (∀ x ∈ U, ∃ c, x ∈ piece c) ↔
      ∀ x ∈ D.verificationPoints U, ∃ c, x ∈ piece c := by
  constructor
  · intro h x hx
    exact h x (D.verificationPoints_subset U hx)
  · intro h x hx
    obtain ⟨i,hi⟩ := D.cover x
    have hbU := hU i ⟨x,hi,hx⟩ (D.base_mem i)
    obtain ⟨c,hc⟩ := h (D.base i) (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbU⟩,rfl⟩)
    exact ⟨c,hpiece c i ⟨D.base i,D.base_mem i,hc⟩ hi⟩

end CellSystem

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

theorem configuration_input_cellwise
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3) (corner : I → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) :
    Cellwise (ConfigurationCells f b grid corner).region P := by
  intro σ hσ y hy
  obtain ⟨x,hx,hxP⟩ := hσ
  exact hP (fun j => σ.val (.inl j)) ⟨x,fun j => hx (.inl j),hxP⟩
    (fun j => hy (.inl j))

theorem configuration_cube_cellwise
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3) (corner : I → Point3)
    (i : Option I) :
    Cellwise (ConfigurationCells f b grid corner).region (unitCube (i.elim grid corner)) := by
  intro σ hσ y hy
  obtain ⟨x,hx,hxC⟩ := hσ
  rw [unitCube_iff_affine] at hxC ⊢
  intro j
  exact AffineSign.weak_transfer .positive (σ.val (.inr (i,j)))
    (hx (.inr (i,j))) (hy (.inr (i,j))) (hxC j)

theorem configuration_piece_cellwise
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3) (corner base : I → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (i : I) :
    Cellwise (ConfigurationCells f b grid corner).region (completePiece P (corner i) (base i)) := by
  let D := ConfigurationCells f b grid corner
  have hp := cellwise_interior D.region D.cover D.frontier P
    (configuration_input_cellwise f b grid corner P hP)
  exact cellwise_component_closure D.region D.preconnected D.cover D.frontier _
    (hp.inter (configuration_cube_cellwise f b grid corner (some i))) (base i)

theorem configuration_demand_cellwise
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (z : Grid3) (corner : I → Point3)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) :
    Cellwise (ConfigurationCells f b (gridCorner z) corner).region (gridDemand P z) := by
  let D := ConfigurationCells f b (gridCorner z) corner
  have hp := cellwise_interior D.region D.cover D.frontier P
    (configuration_input_cellwise f b (gridCorner z) corner P hP)
  have hc := cellwise_interior D.region D.cover D.frontier (unitCube (gridCorner z))
    (configuration_cube_cellwise f b (gridCorner z) corner none)
  exact cellwise_closure D.region D.cover D.frontier _ (hp.inter hc)

def verifierCellBound (n t : ℕ) : ℕ := 4 * (2 * (n + 6*(t+1)) + 1)^3

theorem configuration_cells_card_le
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3) (corner : I → Point3) :
    Fintype.card (RealizedAffineCell (coverPlanes (Candidate := I) f)
      (coverOffsets b grid corner)) ≤ verifierCellBound (Fintype.card J) (Fintype.card I) := by
  have h := realizedAffineCell_card_le (coverPlanes (Candidate := I) f)
    (coverOffsets b grid corner) 3 (by norm_num [Point3, Module.finrank_prod])
  simpa [verifierCellBound, CoverPlaneIndex, Nat.mul_comm] using h

/-- The finite test set is rebuilt from the proposed pieces. It is complete
for the entire closed demand, with no finite-universe assumption. -/
theorem completePiece_verification_points
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (corner base : I → Point3) :
    ∃ W : Finset Point3, (W : Set Point3) ⊆ P ∧
      W.card ≤ verifierCellBound (Fintype.card J) (Fintype.card I) ∧
      ((∀ x ∈ P, ∃ i, x ∈ completePiece P (corner i) (base i)) ↔
        ∀ x ∈ W, ∃ i, x ∈ completePiece P (corner i) (base i)) := by
  let D := ConfigurationCells f b 0 corner
  refine ⟨D.verificationPoints P,D.verificationPoints_subset P,
    (D.verificationPoints_card P).trans (configuration_cells_card_le f b 0 corner),?_⟩
  exact D.verificationPoints_complete P (configuration_input_cellwise f b 0 corner P hP)
    _ (configuration_piece_cellwise f b 0 corner base P hP)

theorem local_completePiece_verification_points
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (z : Grid3) (corner base : I → Point3) :
    ∃ W : Finset Point3, (W : Set Point3) ⊆ gridDemand P z ∧
      W.card ≤ verifierCellBound (Fintype.card J) (Fintype.card I) ∧
      ((∀ x ∈ gridDemand P z, ∃ i, x ∈ completePiece P (corner i) (base i)) ↔
        ∀ x ∈ W, ∃ i, x ∈ completePiece P (corner i) (base i)) := by
  let D := ConfigurationCells f b (gridCorner z) corner
  refine ⟨D.verificationPoints (gridDemand P z),D.verificationPoints_subset _,
    (D.verificationPoints_card _).trans (configuration_cells_card_le f b (gridCorner z) corner),?_⟩
  exact D.verificationPoints_complete _ (configuration_demand_cellwise f b z corner P hP)
    _ (configuration_piece_cellwise f b (gridCorner z) corner base P hP)

end SmallCover
