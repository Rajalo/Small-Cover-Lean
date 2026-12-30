import SmallCover.AffineCoverVerifier
import SmallCover.IncrementalArrangement

/-! Output-sensitive size and work bounds. These count finite tests and edge
queries, not bit operations or elapsed time of the whole sampling algorithm. -/
open scoped BigOperators

namespace SmallCover

theorem verifierCellBound_polynomial (n t : ℕ) :
    verifierCellBound n t ≤ 6912 * (n+t+2)^3 := by
  unfold verifierCellBound
  have hm : 2*(n+6*(t+1))+1 ≤ 12*(n+t+2) := by omega
  calc
    _ ≤ 4*(12*(n+t+2))^3 := by gcongr
    _ = _ := by ring

/-- One graph search per proposed piece, after the incidence and active-cell
tables are available. The bound includes both orientations of every edge. -/
theorem verification_reach_checks_polynomial {C I : Type*}
    [Fintype C] [DecidableEq C] [Fintype I]
    (face : C → C → Bool) (active : I → C → Bool) (start : I → C)
    (n : ℕ) (hC : Fintype.card C ≤ verifierCellBound n (Fintype.card I)) :
    (∑ p, reachRelationChecks (CellFlags.edge face (active p)) (start p)) ≤
      2 * 6912^3 * Fintype.card I * (n+Fintype.card I+2)^9 := by
  have hc := hC.trans (verifierCellBound_polynomial n (Fintype.card I))
  calc
    _ ≤ ∑ _p : I, 2*(Fintype.card C)^3 := by
      exact Finset.sum_le_sum fun p _ => reachRelationChecks_le _ _
    _ = Fintype.card I * (2*(Fintype.card C)^3) := by simp
    _ ≤ Fintype.card I * (2*(6912*(n+Fintype.card I+2)^3)^3) := by gcongr
    _ = _ := by ring

/-- Every finite unit-cube cover, including the returned output itself,
bounds the number of occupied cells. No coordinate bounding-box scan occurs
in this size estimate; enumerating those cells is a separate algorithm. -/
theorem occupied_grid_output_bound {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (pieces : Piece → Set Point3) (corner : Piece → Point3)
    (S : Finset Piece) (hcover : Covers (fun p x => x ∈ pieces p) P S)
    (hsmall : ∀ p ∈ S, pieces p ⊆ unitCube (corner p)) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid P) ∧ Z.card ≤ 27*S.card := by
  classical
  let hf := occupiedGrid_finite_of_cover P pieces corner S hcover hsmall
  exact ⟨hf.toFinset,fun _ => hf.mem_toFinset,occupiedGrid_card_le P pieces corner S hcover hsmall⟩

/-- Polynomial verification-set size in the number of planes and actual
proposed pieces. These points depend on that proposal. -/
theorem output_sensitive_verification_points {J I : Type*}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (corner base : I → Point3) :
    ∃ W : Finset Point3, (W : Set Point3) ⊆ P ∧
      W.card ≤ 6912*(Fintype.card J+Fintype.card I+2)^3 ∧
      ((∀ x ∈ P, ∃ p, x ∈ completePiece P (corner p) (base p)) ↔
        ∀ x ∈ W, ∃ p, x ∈ completePiece P (corner p) (base p)) := by
  obtain ⟨W,hW,hcard,hverify⟩ := completePiece_verification_points f b P hP corner base
  exact ⟨W,hW,hcard.trans (verifierCellBound_polynomial _ _),hverify⟩

end SmallCover
