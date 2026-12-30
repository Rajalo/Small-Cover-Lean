import SmallCover.Draft.VegasGlobal
import SmallCover.Draft.Convention

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

/-! Interpret every returned component as a piece in the overview.
Polyhedral means a finite union of cells cut out by affine comparisons. -/
def admissible (P : Set Point3) (a : Point3) (Q : Set Point3) :=
  Q ⊆ P ∧ Q ⊆ unitCube a ∧
  ∃ U : Set Point3, IsConnected U ∧ IsOpen U ∧ Q = closure U ∧
    ∃ (J : Type) (_ : Finite J) (l : J → Point3 →L[ℝ] ℝ) (d : J → ℝ),
      Cellwise (affineCell l d) U

theorem valid {J : Type} [Fintype J] [DecidableEq J]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (cl : IsClosed P)
    (a x : Point3) (ok : x ∈ interior P ∩ unitCube a) :
    admissible P a (completePiece P a x) := by
  let F : J ⊕ (Fin 3 × Bool) → Point3 →L[ℝ] ℝ := Sum.elim f cubeLinear
  let D : J ⊕ (Fin 3 × Bool) → ℝ := Sum.elim b (cubeBias a)
  have hPref : Cellwise (affineCell F D) P := hP.refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inl j), fun x hx j => hx (Sum.inl j)⟩)
  have hint : Cellwise (affineCell F D) (interior P) :=
    cellwise_interior _ (affineCell_cover F D) (affineCell_closure_cellwise F D) P hPref
  have hcube : Cellwise (affineCell F D) (unitCube a) := (unitCube_cellwise a).refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inr j), fun x hx j => hx (Sum.inr j)⟩)
  have box := cellwise_interior _ (affineCell_cover F D)
    (affineCell_closure_cellwise F D) _ hcube
  obtain ⟨y,h,e⟩ := (open_box_iff P a (completePiece P a x)).mp ⟨x,ok,rfl⟩
  exact ⟨completePiece_subset_polyhedron _ cl _ _,completePiece_subset_cube _ _ _,_,
    isConnected_connectedComponentIn_iff.mpr h,(isOpen_interior.inter isOpen_interior).connectedComponentIn,
    e,_,inferInstance,F,D,cellwise_component _ (affineCell_preconnected F D) _ (hint.inter box) y⟩

omit [NeZero n] in
theorem jobs (T : Triangulated M P) (co : IsCompact P) {O : Whole} (hc : placement P O) :
    (∀ u ∈ O, admissible P u.1 (completePiece P u.1 u.2)) ∧
    (⋃ u ∈ O, completePiece P u.1 u.2) = P := by
  refine ⟨fun u m => valid _ _ _ T.cellwise co.isClosed _ _ (hc.1 u m),Set.Subset.antisymm ?_ ?_⟩
  · exact iUnion₂_subset fun _ _ => completePiece_subset_polyhedron _ co.isClosed _ _
  · intro x hx
    obtain ⟨u,m,v⟩ := hc.2 x hx
    exact Set.mem_iUnion₂.mpr ⟨u,m,v⟩

end SmallCover.Draft.Vegas

