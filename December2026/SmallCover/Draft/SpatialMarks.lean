import SmallCover.Draft.OpenBoxMark
import SmallCover.Draft.FacetPrograms
import SmallCover.Draft.RayShift
import SmallCover.Draft.MeshCover
import Mathlib.Data.Rat.Floor

/-! Only the classical transverse ray crossing theorem is an external premise. Neither the ray choices, the point classifications nor the list of occupied voxels are inputs. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Events Grid Scan Set
variable {n B : ℕ} {M : Fin n → Triple} {P : Set Point3}

/-- Crossing rule for an embedded closed triangulated boundary. No duplicated
facets are permitted in that application. This statement only concerns lines
missing every projected edge and query points off the boundary. -/
def VerticalParity (M : Fin n → Triple) (P : Set Point3) :=
  ∀ x, x ∉ frontier P → (∀ i, avoids (M i) x) →
    ((Finset.univ.filter (fun i => onRay (M i) x)).card % 2 = 1 ↔ x ∈ interior P)

def above (B : ℕ) (z : Grid3) (p : Triple) :=
  rayHit p (z.1+1/(scale B:ℚ)) (z.2.1+1/(scale B:ℚ)^2) (z.2.2+1/2)
theorem above_iff (B : ℕ) (z : Grid3) (p : Triple) :
    above B z p = true ↔ onRay p (base B z) := by
  simp [above,rayHit_iff,base]

def mark3 (M : Fin n → Triple) (B : ℕ) (z : Grid3) : Bool :=
  (List.finRange n).any (fun i => boxHit (M i) z) ||
    decide ((Finset.univ.filter (fun i => above B z (M i) = true)).card % 2 = 1)

theorem mark3_iff (T : Triangulated M P) (h : inputHeight M B)
    (crossing : VerticalParity M P) (z : Grid3) :
    mark3 M B z = true ↔ z ∈ occupiedGrid P := by
  have box : (List.finRange n).any (fun i => boxHit (M i) z) = true ↔
      (frontier P ∩ strictCube (gridCorner z)).Nonempty := by
    simp only [List.any_eq_true,List.mem_finRange,true_and,boxHit_iff]
    constructor
    · rintro ⟨i,x,g,c⟩
      exact ⟨x,(T.mesh x).mpr ⟨i,g⟩,c⟩
    rintro ⟨x,g,c⟩
    obtain ⟨i,a⟩ := (T.mesh x).mp g
    exact ⟨i,x,a,c⟩
  simp only [mark3,Bool.or_eq_true,box,decide_eq_true_eq,occupiedGrid,mem_setOf_eq,cube_int]
  apply Iff.symm
  apply box_classification T.regular (strictCube_open _) (cube_conn _) (base_in B z)
  intro off
  have e : Finset.univ.filter (fun i => above B z (M i) = true) =
      Finset.univ.filter (fun i => onRay (M i) (base B z)) := by
    ext i; simp only [Finset.mem_filter,above_iff]
  rw [e]
  exact crossing _ off (fun i => no_edge (h i) z)

variable [NeZero n]
def integers (M : Fin n → Triple) (j : Fin 3) :=
  Finset.Icc (⌊floorVertex M j⌋-1) ⌊ceilVertex M j⌋
def cells (M : Fin n → Triple) :=
  (integers M 0).product ((integers M 1).product (integers M 2))
def occupied (M : Fin n → Triple) (B : ℕ) :=
  (cells M).filter fun z => mark3 M B z = true
theorem cells_eq (M : Fin n → Triple) : cells M = scan (meshLo M) (meshHi M) := by
  simp only [cells,integers,scan,meshLo,meshHi,vectorPoint,slab,Rat.floor_cast]
theorem occupied_iff (T : Triangulated M P) (h : inputHeight M B)
    (crossing : VerticalParity M P) (co : IsCompact P) (z : Grid3) :
    z ∈ occupied M B ↔ z ∈ occupiedGrid P := by
  rw [occupied,cells_eq,Finset.mem_filter,mark3_iff T h crossing]
  exact ⟨And.right,fun a => ⟨scan_has (mesh_box T co) a,a⟩⟩

end SmallCover.Draft.Ray
