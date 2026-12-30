import SmallCover.Basic

/-!
# Elementary geometric facts used by localization

The grid cells and cubes here are closed. Thus the bound 27 includes all
boundary contacts, even when a cube is exactly aligned with the grid.
-/

noncomputable section
open scoped Classical

namespace SmallCover

abbrev Point3 := ℝ × ℝ × ℝ
abbrev Grid3 := ℤ × ℤ × ℤ

def unitCube (a : Point3) : Set Point3 :=
  {x | a.1 ≤ x.1 ∧ x.1 ≤ a.1 + 1 ∧
    a.2.1 ≤ x.2.1 ∧ x.2.1 ≤ a.2.1 + 1 ∧
    a.2.2 ≤ x.2.2 ∧ x.2.2 ≤ a.2.2 + 1}

def gridCorner (z : Grid3) : Point3 := (z.1, z.2.1, z.2.2)

def MeetsGrid (a : Point3) (z : Grid3) : Prop :=
  (unitCube a ∩ unitCube (gridCorner z)).Nonempty

def nearbyGrid (a : Point3) : Finset Grid3 :=
  (Finset.Icc (⌊a.1⌋ - 1) (⌊a.1⌋ + 1)).product
    ((Finset.Icc (⌊a.2.1⌋ - 1) (⌊a.2.1⌋ + 1)).product
      (Finset.Icc (⌊a.2.2⌋ - 1) (⌊a.2.2⌋ + 1)))

theorem interval_grid_index (a x : ℝ) (z : ℤ)
    (hax : a ≤ x) (hxa : x ≤ a + 1)
    (hzx : (z : ℝ) ≤ x) (hxz : x ≤ (z : ℝ) + 1) :
    ⌊a⌋ - 1 ≤ z ∧ z ≤ ⌊a⌋ + 1 := by
  have hl := Int.floor_le a
  have hu := Int.lt_floor_add_one a
  constructor
  · have hr : (⌊a⌋ : ℝ) - 1 ≤ (z : ℝ) := by linarith
    exact_mod_cast hr
  · have hr : (z : ℝ) < (⌊a⌋ : ℝ) + 2 := by linarith
    have hi : z < ⌊a⌋ + 2 := by exact_mod_cast hr
    omega

theorem meetsGrid_mem_nearby (a : Point3) (z : Grid3) (h : MeetsGrid a z) :
    z ∈ nearbyGrid a := by
  obtain ⟨x, ha, hz⟩ := h
  obtain ⟨ha1, ha2, ha3, ha4, ha5, ha6⟩ := ha
  obtain ⟨hz1, hz2, hz3, hz4, hz5, hz6⟩ := hz
  have h1 := interval_grid_index a.1 x.1 z.1 ha1 ha2 hz1 hz2
  have h2 := interval_grid_index a.2.1 x.2.1 z.2.1 ha3 ha4 hz3 hz4
  have h3 := interval_grid_index a.2.2 x.2.2 z.2.2 ha5 ha6 hz5 hz6
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h1,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr h2, Finset.mem_Icc.mpr h3⟩⟩

theorem nearbyGrid_card (a : Point3) : (nearbyGrid a).card = 27 := by
  have hc (m : ℤ) : (Finset.Icc (m - 1) (m + 1)).card = 3 := by
    rw [Int.card_Icc]
    have he : m + 1 + 1 - (m - 1) = 3 := by omega
    rw [he]
    rfl
  simp [nearbyGrid, hc]

theorem at_most_27_grid_cells (a : Point3) (Z : Finset Grid3)
    (hZ : ∀ z ∈ Z, MeetsGrid a z) : Z.card ≤ 27 := by
  have hs : Z ⊆ nearbyGrid a := fun z hz => meetsGrid_mem_nearby a z (hZ z hz)
  simpa only [nearbyGrid_card] using Finset.card_le_card hs

/-- Localizing demands does not require clipping admissible pieces. -/
theorem translation_localization (a : Point3) (z : Grid3) (h : MeetsGrid a z) :
    (z.1 : ℝ) - 1 ≤ a.1 ∧ a.1 ≤ (z.1 : ℝ) + 1 ∧
    (z.2.1 : ℝ) - 1 ≤ a.2.1 ∧ a.2.1 ≤ (z.2.1 : ℝ) + 1 ∧
    (z.2.2 : ℝ) - 1 ≤ a.2.2 ∧ a.2.2 ≤ (z.2.2 : ℝ) + 1 := by
  obtain ⟨x, ha, hz⟩ := h
  rcases ha with ⟨h1, h2, h3, h4, h5, h6⟩
  rcases hz with ⟨g1, g2, g3, g4, g5, g6⟩
  change (z.1 : ℝ) ≤ x.1 at g1
  change x.1 ≤ (z.1 : ℝ) + 1 at g2
  change (z.2.1 : ℝ) ≤ x.2.1 at g3
  change x.2.1 ≤ (z.2.1 : ℝ) + 1 at g4
  change (z.2.2 : ℝ) ≤ x.2.2 at g5
  change x.2.2 ≤ (z.2.2 : ℝ) + 1 at g6
  exact ⟨by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

/-- The candidate piece used in the manuscript, before choosing finite encodings.
Applications must require that the base point belongs to the intersected set. -/
def completePiece (P : Set Point3) (a x : Point3) : Set Point3 :=
  closure (connectedComponentIn (interior P ∩ unitCube a) x)

theorem unitCube_closed (a : Point3) : IsClosed (unitCube a) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const (continuous_fst.comp continuous_snd)).inter
        ((isClosed_le (continuous_fst.comp continuous_snd) continuous_const).inter
          ((isClosed_le continuous_const (continuous_snd.comp continuous_snd)).inter
            (isClosed_le (continuous_snd.comp continuous_snd) continuous_const)))))

theorem completePiece_closed (P : Set Point3) (a x : Point3) :
    IsClosed (completePiece P a x) := isClosed_closure

theorem completePiece_connected (P : Set Point3) (a x : Point3)
    (hx : x ∈ interior P ∩ unitCube a) : IsConnected (completePiece P a x) := by
  exact (isConnected_connectedComponentIn_iff.mpr hx).closure

theorem completePiece_subset_cube (P : Set Point3) (a x : Point3) :
    completePiece P a x ⊆ unitCube a := by
  apply closure_minimal _ (unitCube_closed a)
  exact (connectedComponentIn_subset _ _).trans Set.inter_subset_right

theorem completePiece_subset_polyhedron (P : Set Point3) (hP : IsClosed P)
    (a x : Point3) : completePiece P a x ⊆ P := by
  apply closure_minimal _ hP
  exact (connectedComponentIn_subset _ _).trans
    (Set.inter_subset_left.trans interior_subset)

/-- Missing the closure of a region by a closed cover gives an interior witness.
For a finite family of complete pieces, its union is closed. -/
theorem uncovered_closure_has_witness {X : Type*} [TopologicalSpace X]
    (V F : Set X) (hF : IsClosed F) (hmiss : ¬ closure V ⊆ F) :
    ∃ x ∈ V, x ∉ F := by
  by_contra h
  push_neg at h
  exact hmiss (closure_minimal h hF)

/-- The closure test really does produce a witness in V, including when the
first reported uncovered point lies on its boundary. -/
theorem finite_closed_cover_witness {X Candidate : Type*} [TopologicalSpace X]
    [Fintype Candidate] (pieces : Candidate → Set X)
    (hclosed : ∀ f, IsClosed (pieces f)) (V : Set X) (S : Finset Candidate)
    (hmiss : ¬ Covers (fun f x => x ∈ pieces f) (closure V) S) :
    ∃ x ∈ V, ¬ ∃ f ∈ S, x ∈ pieces f := by
  let F : Set X := ⋃ f ∈ S, pieces f
  have hF : IsClosed F := isClosed_biUnion_finset fun f _ => hclosed f
  have hn : ¬ closure V ⊆ F := by
    intro h
    apply hmiss
    intro x hx
    simpa only [F, Set.mem_iUnion, exists_prop] using h hx
  obtain ⟨x, hx, hnot⟩ := uncovered_closure_has_witness V F hF hn
  refine ⟨x, hx, ?_⟩
  simpa only [F, Set.mem_iUnion, exists_prop] using hnot

end SmallCover
