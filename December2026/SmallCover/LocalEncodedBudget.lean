import SmallCover.RationalCover
import SmallCover.LocalComponentCover

/-! One common bounded candidate family realizes the minimum of the geometric
local budget and the size of a given local benchmark cover. -/
noncomputable section
open scoped Classical

namespace SmallCover

def localBudget (n : ℕ) : ℕ := 32 * (n+7)^3

def candidateDenominator (n bits : ℕ) : ℕ :=
  2 ^ localCandidateExponent n (localBudget n) bits

theorem localBudget_pos (n : ℕ) : 0 < localBudget n := by
  unfold localBudget
  positivity

/-- The candidate family is independent of the benchmark. Small benchmark
covers are rationalized; for larger ones the checked geometric budget is used. -/
theorem normalized_encoded_budget {J Piece : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq Piece] (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hP : Cellwise (affineCell f (fun j => (b j : ℝ))) P)
    (bits : ℕ) (hA : ∀ j k, |A j k| ≤ (2 : ℕ)^bits)
    (corner base : Piece → Point3) (O : Finset Piece)
    (hmeet : ∀ c ∈ O, (unitCube (corner c) ∩ unitCube 0).Nonempty)
    (hbase : ∀ c ∈ O, base c ∈ interior P ∩ unitCube (corner c))
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c))
      (closure (interior P ∩ interior (unitCube 0))) O) :
    ∃ T : Finset (EncodedCandidate f (fun j => (b j : ℝ)) P
        (candidateDenominator (Fintype.card J) bits)),
      T.card ≤ min (localBudget (Fintype.card J)) O.card ∧
      Covers (fun c x => x ∈ encodedPiece c)
        (closure (interior P ∩ interior (unitCube 0))) T := by
  by_cases hsmall : O.card ≤ localBudget (Fintype.card J)
  · obtain ⟨T,hT,hcov⟩ := finite_intersecting_encoded_cover A b f hf P hP bits hA
      (localBudget (Fintype.card J)) corner base O hsmall hmeet hbase hcover
    exact ⟨T,by simpa [min_eq_right hsmall] using hT,hcov⟩
  · obtain ⟨B,hB,hbaseB,hcoverB⟩ := local_demand_completePiece_cover f _ P hP 0
    have hmeetB : ∀ c ∈ B, (unitCube (0 : Point3) ∩ unitCube 0).Nonempty := by
      intro _ _
      exact ⟨0,by norm_num [unitCube],by norm_num [unitCube]⟩
    obtain ⟨T,hT,hcov⟩ := finite_intersecting_encoded_cover A b f hf P hP bits hA
      (localBudget (Fintype.card J)) (fun _ : Point3 => 0) id B hB hmeetB hbaseB hcoverB
    refine ⟨T,?_,hcov⟩
    rw [min_eq_left (by omega)]
    exact hT.trans hB

end SmallCover
