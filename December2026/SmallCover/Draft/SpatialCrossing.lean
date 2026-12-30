import SmallCover.Draft.TriangleCrossing
import SmallCover.Draft.SpatialScan

/-! An embedded triangular boundary has no two distinct facets meeting away from their edges. With that input condition, compactness and regular closure suffice for the ray test used by the three-dimensional scan. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set Grid Events
open Scan
variable {n B : ℕ} {M : Fin n → Triple} {P : Set Point3}
def FaceIncidence (M : Fin n → Triple) :=
  ∀ i j, i ≠ j → ∀ z, facePoint (M i) z → facePoint (M j) z →
    ∃ (a b : Fin 3) (t : ℝ), ∀ k : Fin 3,
      coordinate3 k z = (M i a k:ℝ)+t*((M i b k:ℝ)-M i a k)

theorem vertical_parity (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M) :
    VerticalParity M P := by
  intro x off g
  let L (t : ℝ) : Point3 := (x.1,x.2.1,t)
  let A (i) := {z | facePoint (M i) z}
  have mesh (y) : y ∈ frontier P ↔ ∃ i, y ∈ A i := T.mesh y
  have eq : Finset.univ.filter (fun k => onRay (M k) x) = ahead L A x.2.2 := by
    ext i
    simp only [Finset.mem_filter,ahead,Finset.mem_univ,true_and,onRay]
    constructor
    · rintro ⟨w,m,e,d,t⟩
      exact ⟨w.2.2,t,by change facePoint _ (x.1,x.2.1,w.2.2); rw [← e,← d]; exact m⟩
    rintro ⟨z,t,m⟩
    exact ⟨_,m,rfl,rfl,t⟩
  rw [eq]
  refine parity_rule T.regular co mesh (fun i => face_closed _) (L:=L)
    (by unfold L; fun_prop) (fun w => w.2.2) (by fun_prop) (fun _ => rfl) ?_ ?_ x.2.2 off
  · intro i j v m k
    by_contra neq
    obtain ⟨a,b,t,r⟩ := inc i j (Ne.symm neq) (L v) m k
    exact g i a b t ⟨r 0,r 1⟩
  intro i v hit
  refine ⟨support (M i),normalZ (M i),vertical_coeff (g i) hit,
    fun z h => (normal_value _ h).trans (normal_value _ hit).symm,?_⟩
  intro y
  simp [support,L,coordinate3]; ring

theorem embedded_scan [NeZero n] {F : Type} (T : Triangulated M P) (h : inputHeight M B)
    (inc : FaceIncidence M) (co : IsCompact P) (conn : IsPreconnected (interior P))
    (O : Finset F) (corner : F → Point3) (cov : Covers (fun c x => x ∈ unitCube (corner c)) P O) :
    (∀ z, z ∈ (scanProgram M B).val ↔ z ∈ occupiedGrid P) ∧
    (∀ z ∈ cells M, ∀ i, Pair.fits (testWidth B) (tasks M B z i)) ∧
    bitCharge (scanWidth n B) (scanProgram M B).work ≤ scanTime n B O.card :=
  spatial_listing T h (vertical_parity T co inc) co conn O corner cov

end SmallCover.Draft.Ray
