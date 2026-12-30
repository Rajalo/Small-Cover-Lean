import SmallCover.RationalCover
import SmallCover.GridLocalization
import Mathlib.Topology.Homeomorph.Lemmas

/-! Coordinate changes for the actual complete-piece model. Grid translation
preserves interiors, components, closures, and the integer normal matrix. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def localRegion (P : Set Point3) (v : Point3) : Set Point3 :=
  (Homeomorph.addRight v) ⁻¹' P

theorem localRegion_interior (P : Set Point3) (v : Point3) :
    interior (localRegion P v) = (Homeomorph.addRight v) ⁻¹' interior P :=
  ((Homeomorph.addRight v).preimage_interior P).symm

theorem unitCube_add_iff (a v x : Point3) :
    x + v ∈ unitCube (a + v) ↔ x ∈ unitCube a := by
  dsimp [unitCube]
  constructor <;> rintro ⟨h1,h2,h3,h4,h5,h6⟩ <;>
    (repeat' constructor) <;> linarith

theorem unitCube_preimage_add (a v : Point3) :
    (Homeomorph.addRight v) ⁻¹' unitCube (a+v) = unitCube a := by
  ext x
  exact unitCube_add_iff a v x

theorem local_ambient_preimage (P : Set Point3) (a v : Point3) :
    interior (localRegion P v) ∩ unitCube a =
      (Homeomorph.addRight v) ⁻¹' (interior P ∩ unitCube (a+v)) := by
  rw [Set.preimage_inter, localRegion_interior, unitCube_preimage_add]

theorem local_base_valid (P : Set Point3) (a v y : Point3)
    (hy : y ∈ interior P ∩ unitCube a) :
    y-v ∈ interior (localRegion P v) ∩ unitCube (a-v) := by
  rw [local_ambient_preimage]
  simpa using hy

theorem completePiece_image_add (P : Set Point3) (a v y : Point3)
    (hy : y ∈ interior (localRegion P v) ∩ unitCube a) :
    (Homeomorph.addRight v) '' completePiece (localRegion P v) a y =
      completePiece P (a+v) (y+v) := by
  unfold completePiece
  rw [(Homeomorph.addRight v).image_closure,
    (Homeomorph.addRight v).image_connectedComponentIn hy,
    local_ambient_preimage, (Homeomorph.addRight v).image_preimage]
  rfl

theorem completePiece_add_iff (P : Set Point3) (a v y x : Point3)
    (hy : y ∈ interior (localRegion P v) ∩ unitCube a) :
    x ∈ completePiece (localRegion P v) a y ↔
      x+v ∈ completePiece P (a+v) (y+v) := by
  rw [← completePiece_image_add P a v y hy]
  constructor
  · intro hx
    exact ⟨x,hx,rfl⟩
  · rintro ⟨w,hw,he⟩
    have h : w = x := add_right_cancel he
    simpa [h] using hw

theorem completePiece_sub_iff (P : Set Point3) (a v y x : Point3)
    (hy : y ∈ interior P ∩ unitCube a) :
    x-v ∈ completePiece (localRegion P v) (a-v) (y-v) ↔ x ∈ completePiece P a y := by
  simpa using completePiece_add_iff P (a-v) v (y-v) (x-v) (local_base_valid P a v y hy)

theorem gridDemand_preimage (P : Set Point3) (z : Grid3) :
    (Homeomorph.addRight (gridCorner z)) ⁻¹' gridDemand P z =
      closure (interior (localRegion P (gridCorner z)) ∩ interior (unitCube 0)) := by
  unfold gridDemand
  rw [(Homeomorph.addRight _).preimage_closure, Set.preimage_inter,
    (Homeomorph.addRight _).preimage_interior,
    (Homeomorph.addRight _).preimage_interior]
  have h := unitCube_preimage_add 0 (gridCorner z)
  simpa [localRegion] using congrArg (fun C : Set Point3 =>
    closure (interior ((Homeomorph.addRight (gridCorner z)) ⁻¹' P) ∩ interior C)) h

theorem gridDemand_sub_iff (P : Set Point3) (z : Grid3) (x : Point3) :
    x-gridCorner z ∈ closure (interior (localRegion P (gridCorner z)) ∩ interior (unitCube 0)) ↔
      x ∈ gridDemand P z := by
  rw [← gridDemand_preimage]
  simp

theorem cubes_meet_sub (a v : Point3) (h : (unitCube a ∩ unitCube v).Nonempty) :
    (unitCube (a-v) ∩ unitCube 0).Nonempty := by
  obtain ⟨x,hxa,hxv⟩ := h
  refine ⟨x-v, ?_, ?_⟩
  · simpa using (unitCube_add_iff (a-v) v (x-v)).mp (by simpa using hxa)
  · exact (unitCube_add_iff 0 v (x-v)).mp (by simpa using hxv)

theorem localRegion_cellwise {J : Type*}
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (v : Point3) :
    Cellwise (affineCell f (fun j => b j + f j v)) (localRegion P v) := by
  intro σ hσ y hy
  obtain ⟨x,hx,hxP⟩ := hσ
  have hc (w : Point3) (hw : w ∈ affineCell f (fun j => b j + f j v) σ) :
      w+v ∈ affineCell f b σ := by
    intro j
    simpa [affineValue, map_add, add_assoc, add_comm, add_left_comm] using hw j
  exact hP σ ⟨x+v,hc x hx,hxP⟩ (hc y hy)

def gridCoordinates (z : Grid3) : Fin 3 → ℤ := ![z.1,z.2.1,z.2.2]

def shiftedOffset {J : Type*} (A : Matrix J (Fin 3) ℤ) (b : J → ℤ) (z : Grid3) : J → ℤ :=
  fun j => b j + ∑ k, A j k * gridCoordinates z k

theorem shiftedOffset_cast {J : Type*} (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A) (z : Grid3) :
    (fun j => (shiftedOffset A b z j : ℝ)) = fun j => (b j : ℝ) + f j (gridCorner z) := by
  ext j
  have h := spatialMatrix_apply f j (fun k => (gridCoordinates z k : ℝ))
  rw [hf] at h
  have he : vectorPoint (fun k => (gridCoordinates z k : ℝ)) = gridCorner z := rfl
  rw [he] at h
  simp [shiftedOffset, h, realMatrix]

theorem localRegion_integer_cellwise {J : Type*}
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ) (f : J → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = realMatrix A) (P : Set Point3)
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P) (z : Grid3) :
    Cellwise (affineCell f (fun j => (shiftedOffset A b z j : ℝ)))
      (localRegion P (gridCorner z)) := by
  rw [shiftedOffset_cast A b f hf z]
  exact localRegion_cellwise f _ P hP _

end SmallCover
