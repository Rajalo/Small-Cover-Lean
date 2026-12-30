import SmallCover.SpatialEvents

/-! Fixed-witness membership under motion of one cube. Three coordinate
planes through each witness pin that point in every matching spatial
arrangement. Stored candidate labels still use only input and cube planes. -/
noncomputable section
open scoped Classical

namespace SmallCover

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

abbrev WitnessInput (J W : Type*) := J ⊕ (W × Fin 3)
abbrev WitnessPlane (J W : Type*) := WitnessInput J W ⊕ (Fin 3 × Bool)

def witnessInputPlanes (f : J → Point3 →L[ℝ] ℝ) : WitnessInput J W → Point3 →L[ℝ] ℝ :=
  Sum.elim f (fun q => coordinate3 q.2)

def witnessInputOffsets (b : J → ℝ) (w : W → Point3) : WitnessInput J W → ℝ :=
  Sum.elim b (fun q => -coordinate3 q.2 (w q.1))

def witnessPlanes (f : J → Point3 →L[ℝ] ℝ) : WitnessPlane J W → Point3 →L[ℝ] ℝ :=
  piecePlanes (witnessInputPlanes f)

def witnessOffsets (b : J → ℝ) (w : W → Point3) (a : Point3) : WitnessPlane J W → ℝ :=
  pieceOffsets (witnessInputOffsets b w) a

def witnessOldPlane : J ⊕ (Fin 3 × Bool) → WitnessPlane J W
  | .inl j => .inl (.inl j)
  | .inr j => .inr j

abbrev WitnessSigns (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) :=
  SameRealizedSigns (witnessPlanes (W := W) f) (witnessOffsets b w a)
    (witnessPlanes (W := W) f) (witnessOffsets b w a')

abbrev WitnessCells (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3) (a : Point3) :=
  affineCellSystem (witnessPlanes (W := W) f) (witnessOffsets b w a)

abbrev WitnessMatchedCells (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a') :=
  matchedAffineCellSystem (witnessPlanes (W := W) f) (witnessOffsets b w a)
    (witnessPlanes (W := W) f) (witnessOffsets b w a') h

omit [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem witness_old_value (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a x : Point3) (j : J ⊕ (Fin 3 × Bool)) :
    affineValue (witnessPlanes (W := W) f (witnessOldPlane j))
      (witnessOffsets b w a (witnessOldPlane j)) x =
        affineValue (piecePlanes f j) (pieceOffsets b a j) x := by
  cases j <;> rfl

theorem witness_matched_input (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) :
    CellSystem.MatchedSets (WitnessCells f b w a) (WitnessMatchedCells f b w a a' h) P P := by
  intro σ x hx y hy
  have hxP : x ∈ affineCell f b (fun j => σ.val (.inl (.inl j))) :=
    fun j => hx (.inl (.inl j))
  have hyP : y ∈ affineCell f b (fun j => σ.val (.inl (.inl j))) :=
    fun j => hy (.inl (.inl j))
  exact ⟨fun hp => hP _ ⟨x,hxP,hp⟩ hyP,fun hp => hP _ ⟨y,hyP,hp⟩ hxP⟩

theorem witness_matched_cube (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a') :
    CellSystem.MatchedSets (WitnessCells f b w a) (WitnessMatchedCells f b w a a' h)
      (unitCube a) (unitCube a') := by
  intro σ x hx y hy
  rw [unitCube_iff_affine,unitCube_iff_affine]
  constructor
  · intro hc j
    exact AffineSign.weak_transfer .positive (σ.val (.inr j)) (hx (.inr j)) (hy (.inr j)) (hc j)
  · intro hc j
    exact AffineSign.weak_transfer .positive (σ.val (.inr j)) (hy (.inr j)) (hx (.inr j)) (hc j)

theorem witness_matched_old_cell (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (σ : J ⊕ (Fin 3 × Bool) → AffineSign) :
    CellSystem.MatchedSets (WitnessCells f b w a) (WitnessMatchedCells f b w a a' h)
      (affineCell (piecePlanes f) (pieceOffsets b a) σ)
      (affineCell (piecePlanes f) (pieceOffsets b a') σ) := by
  intro τ x hx y hy
  apply forall_congr'
  intro j
  have hxj := (AffineSign.holds_iff _ _).mp (hx (witnessOldPlane j))
  have hyj := (AffineSign.holds_iff _ _).mp (hy (witnessOldPlane j))
  rw [witness_old_value] at hxj hyj
  simp only [AffineSign.holds_iff,hxj,hyj]

/-- Coordinate planes pin each witness itself, rather than merely transporting
it to some other point with a related combinatorial label. -/
theorem witness_point_fixed (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (i : W) (σ : RealizedAffineCell (witnessPlanes (W := W) f) (witnessOffsets b w a))
    (hx : w i ∈ (WitnessCells f b w a).region σ) :
    w i ∈ (WitnessMatchedCells f b w a a' h).region σ := by
  let E := WitnessMatchedCells f b w a a' h
  obtain ⟨y,hy⟩ := E.nonempty σ
  have hcoord (k : Fin 3) : coordinate3 k y = coordinate3 k (w i) := by
    have hxk := hx (.inl (.inr (i,k)))
    have hyk := hy (.inl (.inr (i,k)))
    change (σ.val (.inl (.inr (i,k)))).holds (coordinate3 k (w i) - coordinate3 k (w i)) at hxk
    change (σ.val (.inl (.inr (i,k)))).holds (coordinate3 k y - coordinate3 k (w i)) at hyk
    have hs : σ.val (.inl (.inr (i,k))) = .zero := by
      apply AffineSign.holds_unique
      · simpa using hxk
      · rfl
    rw [hs] at hyk
    exact sub_eq_zero.mp hyk
  have he : y = w i := by
    apply Prod.ext
    · exact hcoord 0
    · exact Prod.ext (hcoord 1) (hcoord 2)
  exact he ▸ hy

/-- A stored input-plus-cube label is active on one side exactly when it is
active on the other. Witness-plane signs are not added to candidate codes. -/
theorem witness_active_label_iff (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P)
    (σ : J ⊕ (Fin 3 × Bool) → AffineSign) :
    (affineCell (piecePlanes f) (pieceOffsets b a) σ ∩ (interior P ∩ unitCube a)).Nonempty ↔
      (affineCell (piecePlanes f) (pieceOffsets b a') σ ∩ (interior P ∩ unitCube a')).Nonempty := by
  let D := WitnessCells f b w a
  let E := WitnessMatchedCells f b w a a' h
  have hi : D.SameIncidence E := affineCellSystem_sameIncidence _ _ _ _ h
  have hp := (witness_matched_input f b w a a' h P hP).interior hi
  have ha := hp.inter (witness_matched_cube f b w a a' h)
  have hc := witness_matched_old_cell f b w a a' h σ
  constructor
  · rintro ⟨x,hx,hxa⟩
    obtain ⟨τ,hτ⟩ := D.cover x
    exact ⟨E.base τ,(hc τ x hτ _ (E.base_mem τ)).mp hx,
      (ha τ x hτ _ (E.base_mem τ)).mp hxa⟩
  · rintro ⟨x,hx,hxa⟩
    obtain ⟨τ,hτ⟩ := E.cover x
    exact ⟨D.base τ,(hc τ _ (D.base_mem τ) x hτ).mpr hx,
      (ha τ _ (D.base_mem τ) x hτ).mpr hxa⟩

/-- Corresponding coarse active labels define complete pieces with exactly the
same hit pattern on the fixed witness list. Base choices may be unrelated. -/
theorem witness_completePiece_hits (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P)
    (σ : J ⊕ (Fin 3 × Bool) → AffineSign) (y y' : Point3)
    (hy : y ∈ affineCell (piecePlanes f) (pieceOffsets b a) σ)
    (hy' : y' ∈ affineCell (piecePlanes f) (pieceOffsets b a') σ)
    (ha : y ∈ interior P ∩ unitCube a) (ha' : y' ∈ interior P ∩ unitCube a')
    (i : W) : w i ∈ completePiece P a y ↔ w i ∈ completePiece P a' y' := by
  let D := WitnessCells f b w a
  let E := WitnessMatchedCells f b w a a' h
  have hi : D.SameIncidence E := affineCellSystem_sameIncidence _ _ _ _ h
  have hp := (witness_matched_input f b w a a' h P hP).interior hi
  have hamb := hp.inter (witness_matched_cube f b w a a' h)
  obtain ⟨τ,hτ⟩ := D.cover y
  have hdA : D.region τ ⊆ interior P ∩ unitCube a := hamb.cellwise_left τ ⟨y,hτ,ha⟩
  have hc := (D.preconnected τ).subset_connectedComponentIn (D.base_mem τ) hdA hτ
  have he := connectedComponentIn_eq hc
  have hcoarse : E.base τ ∈ affineCell (piecePlanes f) (pieceOffsets b a') σ :=
    (witness_matched_old_cell f b w a a' h σ τ y hτ _ (E.base_mem τ)).mp hy
  have hcoarseA : affineCell (piecePlanes f) (pieceOffsets b a') σ ⊆
      interior P ∩ unitCube a' := pieceAmbient_cellwise f b P hP a' σ ⟨y',hy',ha'⟩
  have hc' := (affineCell_preconnected (piecePlanes f) (pieceOffsets b a') σ).subset_connectedComponentIn
    hcoarse hcoarseA hy'
  have he' := connectedComponentIn_eq hc'
  have hpieces := hamb.component_closure hi τ
  rw [he,he'] at hpieces
  obtain ⟨ρ,hρ⟩ := D.cover (w i)
  exact hpieces ρ (w i) hρ (w i) (witness_point_fixed f b w a a' h i ρ hρ)

theorem witness_pieceCell_hits (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (a a' : Point3) (h : WitnessSigns f b w a a')
    (P : Set Point3) (hP : Cellwise (affineCell f b) P)
    (c : PieceCell f b P a) (c' : PieceCell f b P a')
    (hlabel : c.val.val = c'.val.val) (i : W) :
    w i ∈ completePiece P a (pieceCellBase f b P a c) ↔
      w i ∈ completePiece P a' (pieceCellBase f b P a' c') := by
  have hc := pieceCellBase_mem f b P a c
  have hc' := pieceCellBase_mem f b P a' c'
  apply witness_completePiece_hits f b w a a' h P hP c.val.val _ _ hc.1 _ hc.2 hc'.2 i
  rw [hlabel]
  exact hc'.1

end SmallCover
