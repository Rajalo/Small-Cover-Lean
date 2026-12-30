import SmallCover.IncidenceVerifier

/-! Instantiate the finite Boolean verifier on actual complete pieces. An
anchor is a realized cell containing the piece's base. The table algorithms
are executable; this geometric interface still uses the abstract realized-cell
type, whose computational enumeration is proved in IncrementalArrangement. -/
noncomputable section
open scoped Classical

namespace SmallCover

theorem AffineSign.nonnegative_iff {s : AffineSign} {r : ℝ} (h : s.holds r) :
    s ≠ .negative ↔ 0 ≤ r := by
  cases s <;> simp_all [AffineSign.holds]
  linarith

variable {J I : Type*} [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]

abbrev VerificationCell (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) :=
  RealizedAffineCell (coverPlanes (Candidate := I) f) (coverOffsets b grid corner)

def configurationFaceFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (σ τ : VerificationCell f b grid corner) : Bool :=
  decide (SignFace σ.val τ.val)

def configurationInputFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (σ : VerificationCell f b grid corner) : Bool := inside (fun j => σ.val (.inl j))

def configurationCubeFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (p : Option I)
    (σ : VerificationCell f b grid corner) : Bool :=
  decide (∀ j : Fin 3 × Bool, σ.val (.inr (p,j)) ≠ .negative)

def configurationAmbientFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (p : I) (σ : VerificationCell f b grid corner) : Bool :=
  CellFlags.interior (configurationFaceFlag f b grid corner)
    (configurationInputFlag f b grid corner inside) σ &&
      configurationCubeFlag f b grid corner (some p) σ

def configurationHitFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (anchor : I → VerificationCell f b grid corner) (p : I)
    (σ : VerificationCell f b grid corner) : Bool :=
  CellFlags.componentClosure (configurationFaceFlag f b grid corner)
    (configurationAmbientFlag f b grid corner inside p) (anchor p) σ

theorem configurationFaceFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (σ τ : VerificationCell f b grid corner) :
    configurationFaceFlag f b grid corner σ τ = true ↔
      (ConfigurationCells f b grid corner).region σ ⊆
        closure ((ConfigurationCells f b grid corner).region τ) := by
  rw [configurationFaceFlag, decide_eq_true_eq]
  exact (affineCell_subset_closure_iff_signFace _ _ τ.val σ.val
    (realizedRegion_nonempty _ _ τ) (realizedRegion_nonempty _ _ σ)).symm

theorem configurationInputFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (σ : VerificationCell f b grid corner) (x : Point3)
    (hx : x ∈ (ConfigurationCells f b grid corner).region σ) :
    configurationInputFlag f b grid corner inside σ = true ↔
      x ∈ signRegion f b (fun τ => inside τ = true) := by
  have he : (fun j => affineSign (affineValue (f j) (b j) x)) =
      (fun j => σ.val (.inl j)) := by
    funext j
    exact (AffineSign.holds_iff _ _).mp (hx (.inl j))
  change inside _ = true ↔ inside _ = true
  rw [he]

theorem configurationCubeFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (p : Option I)
    (σ : VerificationCell f b grid corner) (x : Point3)
    (hx : x ∈ (ConfigurationCells f b grid corner).region σ) :
    configurationCubeFlag f b grid corner p σ = true ↔ x ∈ unitCube (p.elim grid corner) := by
  rw [configurationCubeFlag, decide_eq_true_eq, unitCube_iff_affine]
  exact forall_congr' fun j => AffineSign.nonnegative_iff (hx (.inr (p,j)))

theorem configurationAmbientFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (p : I) (σ : VerificationCell f b grid corner) (x : Point3)
    (hx : x ∈ (ConfigurationCells f b grid corner).region σ) :
    configurationAmbientFlag f b grid corner inside p σ = true ↔
      x ∈ interior (signRegion f b (fun τ => inside τ = true)) ∩ unitCube (corner p) := by
  let D := ConfigurationCells f b grid corner
  have hp := CellFlags.interior_correct D (configurationFaceFlag f b grid corner)
    (configurationFaceFlag_correct f b grid corner)
    (signRegion f b (fun τ => inside τ = true))
    (configuration_input_cellwise f b grid corner _ (signRegion_cellwise f b _))
    (configurationInputFlag f b grid corner inside)
    (configurationInputFlag_correct f b grid corner inside) hx
  simp only [configurationAmbientFlag, Bool.and_eq_true]
  exact and_congr hp (configurationCubeFlag_correct f b grid corner (some p) σ x hx)

theorem configurationHitFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner base : I → Point3) (inside : (J → AffineSign) → Bool)
    (anchor : I → VerificationCell f b grid corner)
    (hbase : ∀ p, base p ∈ interior (signRegion f b (fun τ => inside τ = true)) ∩
      unitCube (corner p))
    (hanchor : ∀ p, base p ∈ (ConfigurationCells f b grid corner).region (anchor p))
    (p : I) (σ : VerificationCell f b grid corner) (x : Point3)
    (hx : x ∈ (ConfigurationCells f b grid corner).region σ) :
    configurationHitFlag f b grid corner inside anchor p σ = true ↔
      x ∈ completePiece (signRegion f b (fun τ => inside τ = true)) (corner p) (base p) := by
  let D := ConfigurationCells f b grid corner
  let P := signRegion f b (fun τ => inside τ = true)
  let A := interior P ∩ unitCube (corner p)
  have hp := cellwise_interior D.region D.cover D.frontier P
    (configuration_input_cellwise f b grid corner P (signRegion_cellwise f b _))
  have ha : Cellwise D.region A :=
    hp.inter (configuration_cube_cellwise f b grid corner (some p))
  have hs := (configurationAmbientFlag_correct f b grid corner inside p (anchor p)
    (base p) (hanchor p)).mpr (hbase p)
  have hc := CellFlags.componentClosure_correct D (configurationFaceFlag f b grid corner)
    (configurationFaceFlag_correct f b grid corner) A ha
    (configurationAmbientFlag f b grid corner inside p)
    (configurationAmbientFlag_correct f b grid corner inside p) hs hx
  have hcomponent := (D.preconnected (anchor p)).subset_connectedComponentIn
    (D.base_mem (anchor p)) (ha (anchor p) ⟨base p,hanchor p,hbase p⟩) (hanchor p)
  have he := connectedComponentIn_eq hcomponent
  change _ ↔ x ∈ closure (connectedComponentIn A (base p))
  rw [he] at hc
  exact hc

def configurationCoverFlag (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner : I → Point3) (inside : (J → AffineSign) → Bool)
    (anchor : I → VerificationCell f b grid corner) : Bool :=
  CellFlags.covers (configurationInputFlag f b grid corner inside)
    (configurationHitFlag f b grid corner inside anchor)

theorem configurationCoverFlag_correct (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (grid : Point3) (corner base : I → Point3) (inside : (J → AffineSign) → Bool)
    (anchor : I → VerificationCell f b grid corner)
    (hbase : ∀ p, base p ∈ interior (signRegion f b (fun τ => inside τ = true)) ∩
      unitCube (corner p))
    (hanchor : ∀ p, base p ∈ (ConfigurationCells f b grid corner).region (anchor p)) :
    configurationCoverFlag f b grid corner inside anchor = true ↔
      ∀ x ∈ signRegion f b (fun τ => inside τ = true),
        ∃ p, x ∈ completePiece (signRegion f b (fun τ => inside τ = true)) (corner p) (base p) :=
  CellFlags.covers_correct (ConfigurationCells f b grid corner) _
    (configurationInputFlag f b grid corner inside)
    (configurationInputFlag_correct f b grid corner inside) _
    (configurationHitFlag f b grid corner inside anchor)
    (configurationHitFlag_correct f b grid corner base inside anchor hbase hanchor)

end SmallCover
