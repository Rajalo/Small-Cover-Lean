import SmallCover.AffineTransport
import SmallCover.PolyhedralTraces

/-! Exact cover transport for moving cubes when the overlaid spatial
arrangements have the same realized sign labels. The downstream SpatialEvents
module establishes this hypothesis from explicit affine parameter-event signs. -/
noncomputable section
open scoped Classical

namespace SmallCover

abbrev CoverPlaneIndex (J Candidate : Type*) := J ⊕ (Option Candidate × (Fin 3 × Bool))

variable {J Candidate : Type*} [Fintype J] [DecidableEq J]
  [Fintype Candidate] [DecidableEq Candidate]

/-- The extra `none` cube is the fixed demand cube; `some c` is a moving cube. -/
def coverPlanes (f : J → Point3 →L[ℝ] ℝ) : CoverPlaneIndex J Candidate → Point3 →L[ℝ] ℝ :=
  Sum.elim f (fun j => cubeLinear j.2)

def coverOffsets (b : J → ℝ) (grid : Point3) (corner : Candidate → Point3) :
    CoverPlaneIndex J Candidate → ℝ :=
  Sum.elim b (fun j => cubeBias (j.1.elim grid corner) j.2)

abbrev ConfigurationSigns (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3)
    (corner corner' : Candidate → Point3) :=
  SameRealizedSigns (coverPlanes f) (coverOffsets b grid corner)
    (coverPlanes f) (coverOffsets b grid corner')

abbrev ConfigurationCells (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3)
    (corner : Candidate → Point3) :=
  affineCellSystem (coverPlanes f) (coverOffsets b grid corner)

abbrev CorrespondingCells (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (grid : Point3)
    (corner corner' : Candidate → Point3) (h : ConfigurationSigns f b grid corner corner') :=
  matchedAffineCellSystem (coverPlanes f) (coverOffsets b grid corner)
    (coverPlanes f) (coverOffsets b grid corner') h

theorem configuration_matched_input (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner corner' : Candidate → Point3)
    (h : ConfigurationSigns f b grid corner corner') (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) :
    CellSystem.MatchedSets (ConfigurationCells f b grid corner)
      (CorrespondingCells f b grid corner corner' h) P P := by
  intro σ x hx y hy
  have hxP : x ∈ affineCell f b (fun j => σ.val (Sum.inl j)) := fun j => hx (Sum.inl j)
  have hyP : y ∈ affineCell f b (fun j => σ.val (Sum.inl j)) := fun j => hy (Sum.inl j)
  exact ⟨fun hxA => hP _ ⟨x, hxP, hxA⟩ hyP, fun hyA => hP _ ⟨y, hyP, hyA⟩ hxP⟩

theorem configuration_matched_cube (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner corner' : Candidate → Point3)
    (h : ConfigurationSigns f b grid corner corner') (i : Option Candidate) :
    CellSystem.MatchedSets (ConfigurationCells f b grid corner)
      (CorrespondingCells f b grid corner corner' h)
      (unitCube (i.elim grid corner)) (unitCube (i.elim grid corner')) := by
  intro σ x hx y hy
  rw [unitCube_iff_affine, unitCube_iff_affine]
  constructor
  · intro hc j
    exact AffineSign.weak_transfer .positive (σ.val (Sum.inr (i, j)))
      (hx (Sum.inr (i, j))) (hy (Sum.inr (i, j))) (hc j)
  · intro hc j
    exact AffineSign.weak_transfer .positive (σ.val (Sum.inr (i, j)))
      (hy (Sum.inr (i, j))) (hx (Sum.inr (i, j))) (hc j)

/-- The actual topological coverage-transport theorem, including arbitrary
real bases, lower-dimensional cells, zero signs, and all demand boundary points.
The same finite index set is used, so no piece is added during transport. -/
theorem completePiece_cover_transport (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P)
    (grid : Point3) (corner corner' base : Candidate → Point3)
    (hbase : ∀ c, base c ∈ interior P ∩ unitCube (corner c))
    (hsigns : ConfigurationSigns f b grid corner corner') :
    ∃ base' : Candidate → Point3,
      (∀ c, base' c ∈ interior P ∩ unitCube (corner' c)) ∧
      ∀ S : Finset Candidate,
        Covers (fun c x => x ∈ completePiece P (corner c) (base c))
          (closure (interior P ∩ interior (unitCube grid))) S ↔
        Covers (fun c x => x ∈ completePiece P (corner' c) (base' c))
          (closure (interior P ∩ interior (unitCube grid))) S := by
  let D := ConfigurationCells f b grid corner
  let E := CorrespondingCells f b grid corner corner' hsigns
  have hi : D.SameIncidence E := affineCellSystem_sameIncidence _ _ _ _ hsigns
  have hp : CellSystem.MatchedSets D E P P := configuration_matched_input f b grid corner corner' hsigns P hP
  have hpi := hp.interior hi
  have ha (c : Candidate) : CellSystem.MatchedSets D E
      (interior P ∩ unitCube (corner c)) (interior P ∩ unitCube (corner' c)) :=
    hpi.inter (configuration_matched_cube f b grid corner corner' hsigns (some c))
  let label (c : Candidate) := Classical.choose (D.cover (base c))
  have hl (c : Candidate) : base c ∈ D.region (label c) := Classical.choose_spec (D.cover (base c))
  let base' (c : Candidate) := E.base (label c)
  have hb' (c : Candidate) : base' c ∈ interior P ∩ unitCube (corner' c) :=
    (ha c (label c) (base c) (hl c) _ (E.base_mem _)).mp (hbase c)
  have hpieces (c : Candidate) : CellSystem.MatchedSets D E
      (completePiece P (corner c) (base c)) (completePiece P (corner' c) (base' c)) := by
    have hactive : CellActive D.region (interior P ∩ unitCube (corner c)) (label c) :=
      ⟨base c, hl c, hbase c⟩
    have hc := (D.preconnected (label c)).subset_connectedComponentIn (D.base_mem _)
      ((ha c).cellwise_left (label c) hactive) (hl c)
    have he := connectedComponentIn_eq hc
    have ht := (ha c).component_closure hi (label c)
    rw [he] at ht
    exact ht
  have hgrid : CellSystem.MatchedSets D E (unitCube grid) (unitCube grid) :=
    configuration_matched_cube f b grid corner corner' hsigns none
  have hU := (hpi.inter (hgrid.interior hi)).closure hi
  refine ⟨base', hb', fun S => ?_⟩
  exact CellSystem.matched_covers_iff D E _ _ hU _ _ hpieces S

end SmallCover
