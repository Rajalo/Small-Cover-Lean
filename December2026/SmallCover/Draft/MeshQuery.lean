import SmallCover.Draft.MeshBox

/-! One point-membership bit per realized cell suffices. The query only has to classify the rational representatives, even on mesh faces. Both the scan limits and its predicate are assembled here. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open Set Grid Scan
variable {n : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3}

def ratA (M : Fin n → Triple) : Matrix (Fin n) (Fin 3) ℚ :=
  fun i j => (planeRows M i j:ℚ)
def ratB (M : Fin n → Triple) : Fin n → ℚ := fun i => (planeBias M i:ℚ)
def meshSamples (M : Fin n → Triple) :=
  listedArrangementPoints (List.finRange n) 0 (ratA M) (ratB M)
def sampleBits (M : Fin n → Triple) (hit : (Fin 3 → ℚ) → Bool) :=
  ((meshSamples M).filter (fun q => hit q = true)).image (rationalLabelAt (ratA M) (ratB M))
def meshMember (M : Fin n → Triple) (hit : (Fin 3 → ℚ) → Bool) (σ : Fin n → AffineSign) :=
  decide (σ ∈ sampleBits M hit)

omit [NeZero n] in
theorem rat_forms (M : Fin n → Triple) :
    spatialMatrix (integerSpatialForms (planeRows M)) = fun i j => (ratA M i j:ℝ) := by
  rw [integerSpatialForms_matrix]
  ext i j
  simp [ratA,realMatrix]

theorem mesh_samples (M : Fin n → Triple) : (meshSamples M).card ≤ 4*(2*n+1)^3 := by
  simpa [meshSamples] using listedArrangementPoints_card (List.finRange n) 0 (ratA M) (ratB M)
    _ (fun j k => congrFun (congrFun (rat_forms M) j) k)

variable {hit : (Fin 3 → ℚ) → Bool}
def readsMesh (M : Fin n → Triple) (P : Set Point3) (hit : (Fin 3 → ℚ) → Bool) :=
  ∀ q ∈ meshSamples M, hit q = true ↔ vectorPoint (fun k => (q k:ℝ)) ∈ P

theorem mesh_labels (T : Triangulated M P) (h : readsMesh M P hit) :
    RationalInputRegion (ratB M) (meshMember M hit) (integerSpatialForms (planeRows M)) = P := by
  let f := integerSpatialForms (planeRows M)
  let b := fun j => (ratB M j:ℝ)
  have cell : Cellwise (affineCell f b) P := by simpa [f,b,ratB] using T.cellwise
  ext x
  obtain ⟨σ,hx⟩ := affineCell_cover f b x
  rw [RationalInputRegion,signRegion_mem_of_cell _ _ _ _ hx]
  change decide (σ ∈ sampleBits M hit) = true ↔ x ∈ P
  rw [decide_eq_true_eq]
  constructor
  · intro g
    obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp g
    obtain ⟨a,u⟩ := Finset.mem_filter.mp m
    exact cell _ ⟨_,rationalLabelAt_holds _ _ _ (rat_forms M) q,(h q a).mp u⟩ hx
  intro hp
  have e := (listedArrangementLabels_correct (List.finRange n) 0 (by simp)
    (ratA M) (ratB M) f (rat_forms M) σ).mpr ⟨x,hx⟩
  obtain ⟨q,m,rfl⟩ := Finset.mem_image.mp e
  exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨m,(h q m).mpr
    (cell _ ⟨x,hx,hp⟩ (rationalLabelAt_holds _ _ _ (rat_forms M) q))⟩,rfl⟩

theorem mesh_occupied (T : Triangulated M P) (h : readsMesh M P hit) (co : IsCompact P)
    (z : Grid3) :
    z ∈ (scan (meshLo M) (meshHi M)).filter (fun v =>
      rationalOccupiedFlag (ratA M) (ratB M) (meshMember M hit) (rationalGridCorner v) = true) ↔
      z ∈ occupiedGrid P := by
  have eq := mesh_labels T h
  have e := rational_scan (ratA M) (ratB M) (meshMember M hit) _ (rat_forms M)
    (l:=meshLo M) (u:=meshHi M) (by rw [eq]; exact mesh_box T co) z
  rwa [eq] at e

end SmallCover.Draft.Events
