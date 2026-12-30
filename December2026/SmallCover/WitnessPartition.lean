import SmallCover.WitnessTransport
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! A polynomial-size arrangement in the three translation parameters.
All coefficients may be real. Its cells preserve old active labels and all
fixed-witness memberships; denominator bounds play no role in this theorem. -/
noncomputable section
open scoped Classical

namespace SmallCover

variable {J W : Type*} [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W]

abbrev WitnessEvent (J W : Type*) := FMRows 3 (WitnessPlane J W × Bool)

def witnessOffsetLinear : Point3 →L[ℝ] (WitnessPlane J W → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (fun _ => 0)
    (fun j : Fin 3 × Bool => if j.2 then coordinate3 j.1 else -coordinate3 j.1))

def witnessEventLinear (f : J → Point3 →L[ℝ] ℝ) (r : WitnessEvent J W) : Point3 →L[ℝ] ℝ :=
  (LinearMap.toContinuousLinearMap ((LinearMap.proj r).comp
    (spatialEvents (witnessPlanes (W := W) f)))).comp witnessOffsetLinear

def witnessEventBias (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3) :
    WitnessEvent J W → ℝ := spatialEvents (witnessPlanes (W := W) f) (witnessOffsets b w 0)

def witnessEvents (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3) (a : Point3) :
    WitnessEvent J W → ℝ := spatialEvents (witnessPlanes (W := W) f) (witnessOffsets b w a)

omit [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem witnessOffsets_affine (b : J → ℝ) (w : W → Point3) (a : Point3) :
    witnessOffsets b w a = witnessOffsetLinear a + witnessOffsets b w 0 := by
  ext j
  rcases j with j | ⟨k,s⟩
  · simp [witnessOffsets,pieceOffsets,witnessOffsetLinear]
  · cases s <;> simp [witnessOffsets,pieceOffsets,witnessOffsetLinear,cubeBias]

omit [DecidableEq J] [DecidableEq W] in
theorem witnessEvents_affine (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (a : Point3) (r : WitnessEvent J W) :
    affineValue (witnessEventLinear f r) (witnessEventBias f b w r) a = witnessEvents f b w a r := by
  change spatialEvents (witnessPlanes f) (witnessOffsetLinear a) r +
    spatialEvents (witnessPlanes f) (witnessOffsets b w 0) r =
      spatialEvents (witnessPlanes f) (witnessOffsets b w a) r
  rw [witnessOffsets_affine b w a,map_add]
  rfl

omit [DecidableEq J] [DecidableEq W] in
theorem witnessEvents_preserve (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3)
    (a a' : Point3)
    (h : ∀ r, affineSign (witnessEvents f b w a r) = affineSign (witnessEvents f b w a' r)) :
    WitnessSigns f b w a a' := spatialEvents_sameRealizedSigns _ _ _ h

/-- Cells here are cells in translation space, not spatial cells in P. -/
abbrev WitnessParameterCell (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (w : W → Point3) :=
  RealizedAffineCell (witnessEventLinear f) (witnessEventBias f b w)

omit [DecidableEq J] [DecidableEq W] in
theorem witness_parameter_cell_preserves (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (σ : WitnessParameterCell f b w) {a a' : Point3}
    (ha : a ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ)
    (ha' : a' ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ) :
    WitnessSigns f b w a a' := by
  apply witnessEvents_preserve f b w a a'
  intro r
  have h := AffineSign.holds_unique (affineSign_holds (witnessEvents f b w a r))
    (by simpa only [witnessEvents_affine] using ha r)
  have h' := AffineSign.holds_unique (affineSign_holds (witnessEvents f b w a' r))
    (by simpa only [witnessEvents_affine] using ha' r)
  exact h.trans h'.symm

omit [DecidableEq J] [DecidableEq W] in
theorem witness_event_count :
    Fintype.card (WitnessEvent J W) + 1 ≤
      (2*(Fintype.card J+3*Fintype.card W+6)+1)^8 := by
  simpa [WitnessPlane,WitnessInput,Nat.mul_comm] using
    spatialEvents_card_bound (WitnessPlane J W)

omit [DecidableEq J] [DecidableEq W] in
theorem witness_parameter_cell_count (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) : Fintype.card (WitnessParameterCell f b w) ≤
      32*(2*(Fintype.card J+3*Fintype.card W+6)+1)^24 := by
  have h := realizedAffineCell_card_le (witnessEventLinear f) (witnessEventBias f b w)
    3 (by norm_num [Point3,Module.finrank_prod])
  have he := witness_event_count (J := J) (W := W)
  have hb : 2*Fintype.card (WitnessEvent J W)+1 ≤
      2*(2*(Fintype.card J+3*Fintype.card W+6)+1)^8 := by omega
  apply h.trans
  calc
    _ ≤ 4*(2*(2*(Fintype.card J+3*Fintype.card W+6)+1)^8)^3 := by gcongr
    _ = _ := by ring

def witnessHitCount (P : Set Point3) (w : W → Point3) (a y : Point3) : ℕ :=
  (Finset.univ.filter (fun i => w i ∈ completePiece P a y)).card

theorem witness_hit_count_constant (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (w : W → Point3) (P : Set Point3) (hP : Cellwise (affineCell f b) P)
    (σ : WitnessParameterCell f b w) {a a' : Point3}
    (ha : a ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ)
    (ha' : a' ∈ realizedRegion (witnessEventLinear f) (witnessEventBias f b w) σ)
    (c : PieceCell f b P a) (c' : PieceCell f b P a') (hlabel : c.val.val = c'.val.val) :
    witnessHitCount P w a (pieceCellBase f b P a c) =
      witnessHitCount P w a' (pieceCellBase f b P a' c') := by
  unfold witnessHitCount
  congr 1
  apply Finset.ext
  intro i
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact witness_pieceCell_hits f b w a a'
    (witness_parameter_cell_preserves f b w σ ha ha') P hP c c' hlabel i

end SmallCover
