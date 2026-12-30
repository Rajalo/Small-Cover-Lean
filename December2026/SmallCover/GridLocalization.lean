import SmallCover.LocalComponentCover
import SmallCover.Localization
import Mathlib.Topology.Instances.Irrational

/-! Actual integer-grid localization and geometric charging. No finite demand
set or preselected occupied-cell certificate is assumed. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def gridDemand (P : Set Point3) (z : Grid3) : Set Point3 :=
  closure (interior P ∩ interior (unitCube (gridCorner z)))

def occupiedGrid (P : Set Point3) : Set Grid3 :=
  {z | (interior P ∩ interior (unitCube (gridCorner z))).Nonempty}

def strictCube (a : Point3) : Set Point3 :=
  {x | a.1 < x.1 ∧ x.1 < a.1 + 1 ∧ a.2.1 < x.2.1 ∧ x.2.1 < a.2.1 + 1 ∧
    a.2.2 < x.2.2 ∧ x.2.2 < a.2.2 + 1}

theorem strictCube_open (a : Point3) : IsOpen (strictCube a) :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      ((isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isOpen_lt (continuous_fst.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_snd.comp continuous_snd)).inter
            (isOpen_lt (continuous_snd.comp continuous_snd) continuous_const)))))

theorem strictCube_subset_interior (a : Point3) : strictCube a ⊆ interior (unitCube a) :=
  interior_maximal (fun _ h =>
    ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.1.le, h.2.2.2.2.2.le⟩)
    (strictCube_open a)

theorem grid_interiors_dense : Dense {x : Point3 | ∃ z, x ∈ interior (unitCube (gridCorner z))} := by
  have hd := dense_irrational.prod (dense_irrational.prod dense_irrational)
  apply hd.mono
  intro x hx
  refine ⟨(⌊x.1⌋, ⌊x.2.1⌋, ⌊x.2.2⌋), strictCube_subset_interior _ ?_⟩
  have hfloor {r : ℝ} (h : Irrational r) : (⌊r⌋ : ℝ) < r :=
    lt_of_le_of_ne (Int.floor_le r) (h.ne_int _).symm
  exact ⟨hfloor hx.1, Int.lt_floor_add_one _, hfloor hx.2.1, Int.lt_floor_add_one _,
    hfloor hx.2.2, Int.lt_floor_add_one _⟩

theorem gridDemand_subset_cube (P : Set Point3) (z : Grid3) :
    gridDemand P z ⊆ unitCube (gridCorner z) :=
  closure_minimal (Set.inter_subset_right.trans interior_subset) (unitCube_closed _)

theorem gridDemand_subset (P : Set Point3) (hP : IsClosed P) (z : Grid3) :
    gridDemand P z ⊆ P :=
  closure_minimal (Set.inter_subset_left.trans interior_subset) hP

/-- A benchmark cover bounds the entire occupied grid, not just an arbitrarily
chosen finite collection of its cells. -/
theorem occupiedGrid_subset_nearby {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (pieces : Piece → Set Point3) (corner : Piece → Point3)
    (O : Finset Piece) (hcover : Covers (fun f x => x ∈ pieces f) P O)
    (hsmall : ∀ f ∈ O, pieces f ⊆ unitCube (corner f)) :
    occupiedGrid P ⊆ (O.biUnion (fun f => nearbyGrid (corner f)) : Set Grid3) := by
  intro z hz
  obtain ⟨x, hxP, hxD⟩ := hz
  obtain ⟨f, hf, hxf⟩ := hcover x (interior_subset hxP)
  exact Finset.mem_biUnion.mpr ⟨f, hf, meetsGrid_mem_nearby _ _
    ⟨x, hsmall f hf hxf, interior_subset hxD⟩⟩

theorem occupiedGrid_finite_of_cover {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (pieces : Piece → Set Point3) (corner : Piece → Point3)
    (O : Finset Piece) (hcover : Covers (fun f x => x ∈ pieces f) P O)
    (hsmall : ∀ f ∈ O, pieces f ⊆ unitCube (corner f)) : (occupiedGrid P).Finite :=
  (O.biUnion (fun f => nearbyGrid (corner f))).finite_toSet.subset
    (occupiedGrid_subset_nearby P pieces corner O hcover hsmall)

theorem occupiedGrid_card_le {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (pieces : Piece → Set Point3) (corner : Piece → Point3)
    (O : Finset Piece) (hcover : Covers (fun f x => x ∈ pieces f) P O)
    (hsmall : ∀ f ∈ O, pieces f ⊆ unitCube (corner f)) :
    (occupiedGrid_finite_of_cover P pieces corner O hcover hsmall).toFinset.card ≤ 27 * O.card := by
  calc
    _ ≤ (O.biUnion (fun f => nearbyGrid (corner f))).card := Finset.card_le_card (by
      intro z hz
      exact occupiedGrid_subset_nearby P pieces corner O hcover hsmall
        ((occupiedGrid_finite_of_cover P pieces corner O hcover hsmall).mem_toFinset.mp hz))
    _ ≤ ∑ f ∈ O, (nearbyGrid (corner f)).card := Finset.card_biUnion_le
    _ = _ := by simp [nearbyGrid_card, Nat.mul_comm]

/-- All boundary points are included. Regular closedness and density of grid
interiors are used before passing to the finite union of closed local demands. -/
theorem gridDemand_cover (P : Set Point3) (hregular : closure (interior P) = P)
    (hfinite : (occupiedGrid P).Finite) :
    P = ⋃ z ∈ hfinite.toFinset, gridDemand P z := by
  let F : Set Point3 := ⋃ z ∈ hfinite.toFinset, gridDemand P z
  have hclosed : IsClosed F := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have hsub : interior P ∩ {x | ∃ z, x ∈ interior (unitCube (gridCorner z))} ⊆ F := by
    rintro x ⟨hx, z, hz⟩
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr
      ⟨hfinite.mem_toFinset.mpr ⟨x, hx, hz⟩, subset_closure ⟨hx, hz⟩⟩⟩
  have hint : interior P ⊆ F :=
    (grid_interiors_dense.open_subset_closure_inter isOpen_interior).trans
      (closure_minimal hsub hclosed)
  apply Set.Subset.antisymm
  · intro x hx
    exact closure_minimal hint hclosed (hregular.symm ▸ hx)
  · have hP : IsClosed P := hregular ▸ isClosed_closure
    intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hx
    obtain ⟨_, hxd⟩ := Set.mem_iUnion.mp hz
    exact gridDemand_subset P hP z hxd

/-- Filtering a global cover by intersecting containing cubes covers the full
closed local demand, while retaining connections outside the grid cell. -/
theorem localized_benchmark_covers {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (hP : IsClosed P) (pieces : Piece → Set Point3)
    (corner : Piece → Point3) (O : Finset Piece)
    (hcover : Covers (fun f x => x ∈ pieces f) P O)
    (hsmall : ∀ f ∈ O, pieces f ⊆ unitCube (corner f)) (z : Grid3) :
    Covers (fun f x => x ∈ pieces f) (gridDemand P z)
      (O.filter (fun f => MeetsGrid (corner f) z)) := by
  intro x hx
  obtain ⟨f, hf, hxf⟩ := hcover x (gridDemand_subset P hP z hx)
  refine ⟨f, Finset.mem_filter.mpr ⟨hf, ?_⟩, hxf⟩
  exact ⟨x, hsmall f hf hxf, gridDemand_subset_cube P z hx⟩

/-- The geometric charging inequality, with actual integer grid cells. -/
theorem geometric_local_charge {Piece : Type*} [DecidableEq Piece]
    (Z : Finset Grid3) (corner : Piece → Point3) (O : Finset Piece)
    (k : Z → ℕ) (hk : ∀ z, k z ≤ (O.filter (fun f => MeetsGrid (corner f) z.val)).card) :
    (∑ z, k z) ≤ 27 * O.card := by
  apply sum_local_budgets (Cell := Z) O (fun (f : Piece) (z : Z) => MeetsGrid (corner f) z.val) k hk
  intro f _
  let T : Finset Z := Finset.univ.filter (fun z => MeetsGrid (corner f) z.val)
  have hi : Function.Injective (fun z : Z => z.val) := Subtype.val_injective
  have hc := at_most_27_grid_cells (corner f) (T.image Subtype.val) (by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact (Finset.mem_filter.mp hw).2)
  rwa [Finset.card_image_of_injective _ hi] at hc

end SmallCover
