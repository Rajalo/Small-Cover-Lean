import SmallCover.GlobalGridFamily
import SmallCover.PolyhedralCover
import SmallCover.PieceCompletion

/-! Global bounded-code cover theorem for regular closed integer sign regions.
Occupied grid cells, local encoded covers, budgets, and charging data are all
constructed from a finite real benchmark cover; no such data are assumed. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover
open Draft

def coverApproxFactor (n : ℕ) : ℝ :=
  2056 * (Real.log 6913 + 4*Real.log ((n : ℝ)+2) + 19)

theorem coverApproxFactor_nonneg (n : ℕ) : 0 ≤ coverApproxFactor n := by
  have h1 : 0 ≤ Real.log (6913 : ℝ) := Real.log_nonneg (by norm_num)
  have h2 : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by have h : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  unfold coverApproxFactor
  positivity

/-- The complete global geometric reduction and logarithmic size bound in the
integer sign-description model. This is an existence theorem, not a verified
polynomial-time implementation of the counting and geometric oracles. -/
theorem global_encoded_cover {J Piece : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq Piece] (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hregular : closure (interior P) = P)
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (corner base : Piece → Point3) (O : Finset Piece)
    (hbase : ∀ c ∈ O, base c ∈ interior P ∩ unitCube (corner c))
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c)) P O) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid P) ∧ Z.card ≤ 8*O.card ∧
      ∃ S : Finset (GlobalGridCandidate A b f P (candidateDenominator (Fintype.card J) bits) Z),
        Covers (fun c x => x ∈ globalGridPiece c) P S ∧
        (S.card : ℝ) ≤ coverApproxFactor (Fintype.card J) * O.card := by
  let pieces := fun c => completePiece P (corner c) (base c)
  have hsmall : ∀ c ∈ O, pieces c ⊆ unitCube (corner c) :=
    fun c _ => completePiece_subset_cube P (corner c) (base c)
  have hfinite := occupiedGrid_finite_of_cover P pieces corner O hcover hsmall
  let Z := hfinite.toFinset
  have hZ : ∀ z, z ∈ Z ↔ z ∈ occupiedGrid P := fun z => hfinite.mem_toFinset
  have hZcard : Z.card ≤ 8*O.card :=
    by
      obtain ⟨R,hr,hc⟩ := occupied8 P pieces corner O hsmall hcover
      have eq : Z = R := Finset.ext fun z => (hZ z).trans (hr z).symm
      rwa [eq]
  refine ⟨Z,hZ,hZcard,?_⟩
  have hregions : ∀ x ∈ P, ∃ z : Z, x ∈ gridDemand P z.val := by
    intro x hx
    rw [gridDemand_cover P hregular hfinite] at hx
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hzZ,hxz⟩ := Set.mem_iUnion.mp hz
    exact ⟨⟨z,hzZ⟩,hxz⟩
  let k : Z → ℕ := fun z => min (localBudget (Fintype.card J))
    (O.filter (fun c => z.val ∈ cells8 (corner c))).card
  have hlocal (z : Z) := grid_encoded_budget A b f hf P hP bits hA
    corner base O hbase hcover z.val
  let T (z : Z) := Classical.choose (hlocal z)
  have hT (z : Z) : (T z).card ≤ k z ∧
      Covers (fun c x => x ∈ gridCandidatePiece c) (gridDemand P z.val) (T z) :=
    Classical.choose_spec (hlocal z)
  have hk (z : Z) : 0 < k z := by
    obtain ⟨x,hxP,hxz⟩ := (hZ z.val).mp z.property
    obtain ⟨c,hc,_⟩ := (hT z).2 x (subset_closure ⟨hxP,hxz⟩)
    exact (Finset.card_pos.mpr ⟨c,hc⟩).trans_le (hT z).1
  have hcharge : (∑ z, k z) ≤ 8*O.card :=
    by
      apply le_trans _ (charge8 Z O corner)
      rw [← Finset.sum_attach Z, Finset.attach_eq_univ]
      exact Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
  by_cases hne : P.Nonempty
  · let C := GlobalGridCandidate A b f P (candidateDenominator (Fintype.card J) bits) Z
    let Tglobal (z : Z) : Finset C := liftGridCover z (T z)
    have hTglobal (z : Z) : Covers (fun c x => x ∈ globalGridPiece c)
        (gridDemand P z.val) (Tglobal z) := liftGridCover_covers z (T z) (hT z).2
    have hnC : Nonempty C := by
      obtain ⟨x,hx⟩ := hne
      obtain ⟨z,hz⟩ := hregions x hx
      obtain ⟨c,_,_⟩ := hTglobal z x hz
      exact ⟨c⟩
    letI : Nonempty C := hnC
    let B := Z.card + (10 + 3*(Fintype.card J+7) +
      4*localCandidateExponent (Fintype.card J) (localBudget (Fintype.card J)) bits)
    have hB : 0 < B := by dsimp [B]; omega
    have hM : Fintype.card C ≤ 2^B := globalGridCandidate_card_bound A b f P bits Z
    obtain ⟨S,hS,hScard⟩ := global_cover_from_trace
      (fun c : C => fun x => x ∈ globalGridPiece c) P (fun z : Z => gridDemand P z.val)
      6912 (Fintype.card J) (localBudget (Fintype.card J)) B O.card 8 k (by norm_num)
      hk (fun _ => Nat.min_le_left _ _) hB hM Tglobal hTglobal
      (fun z => (liftGridCover_card_le z (T z)).trans (hT z).1) hregions hcharge
      (fun z => completePiece_cubicTraceBound f (fun j => (b j : ℝ)) P hP
        (globalGridCorner (A := A) (b := b) (f := f) (P := P)) globalGridBase (gridDemand P z.val))
    norm_num only [Nat.cast_ofNat, show (257 : ℝ)*8 = 2056 by norm_num] at hScard
    refine ⟨S,hS,hScard.trans ?_⟩
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg O.card)
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2056)
    have hlog := scaled_polynomial_budget_log 6912 (Fintype.card J)
    norm_num only [Nat.cast_ofNat] at hlog
    exact hlog
  · refine ⟨∅,?_,?_⟩
    · intro x hx
      exact (hne ⟨x,hx⟩).elim
    · simpa using mul_nonneg (coverApproxFactor_nonneg (Fintype.card J)) (Nat.cast_nonneg O.card)

/-- The benchmark need not already consist of complete pieces. Each original
piece must be the closure of its nonempty connected interior and lie in P and
its specified unit cube, exactly as required by the checked completion theorem. -/
theorem global_encoded_cover_of_regular_pieces {J Piece : Type*}
    [Fintype J] [DecidableEq J] [DecidableEq Piece]
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hregularP : closure (interior P) = P)
    (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (Q : Piece → Set Point3) (corner : Piece → Point3) (O : Finset Piece)
    (hcover : Covers (fun c x => x ∈ Q c) P O)
    (hregular : ∀ c ∈ O, closure (interior (Q c)) = Q c)
    (hconn : ∀ c ∈ O, IsConnected (interior (Q c)))
    (hsub : ∀ c ∈ O, Q c ⊆ P) (hsmall : ∀ c ∈ O, Q c ⊆ unitCube (corner c)) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid P) ∧ Z.card ≤ 8*O.card ∧
      ∃ S : Finset (GlobalGridCandidate A b f P (candidateDenominator (Fintype.card J) bits) Z),
        Covers (fun c x => x ∈ globalGridPiece c) P S ∧
        (S.card : ℝ) ≤ coverApproxFactor (Fintype.card J) * O.card := by
  obtain ⟨C,hC,hvalid,hcov⟩ := complete_cover_of_regular_pieces P Q corner O
    hcover hregular hconn hsub hsmall
  obtain ⟨Z,hZ,hZcard,S,hS,hScard⟩ := global_encoded_cover A b f hf P hregularP hP bits hA
    Prod.fst Prod.snd C hvalid hcov
  refine ⟨Z,hZ,hZcard.trans (Nat.mul_le_mul_left 8 hC),S,hS,hScard.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hC) (coverApproxFactor_nonneg _)

end SmallCover
