import SmallCover.Draft.HistoryMass
import SmallCover.Draft.ArrangementCost

/-! Charge the parameter arrangement, the spatial arrangements at its representatives, and one rational membership pass with its actual reachability test count. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.History
set_option maxHeartbeats 2200000

open Finset Lattice
variable {n t s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

open Ray
variable {W L : ℕ}

structure Bounded (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ) (w : Fin t → Point)
    (W : ℕ) : Prop where
  planes : ∀ i j, RatBits (A i j) W
  bias : ∀ i, RatBits (b i) W
  points : ∀ i j, RatBits (w i j) W
def params (W : ℕ) := 39424*W+13184
def localWidth (W : ℕ) := max W (params W+1)
def pCap (n t : ℕ) := 32*(2*(n+3*t+6)+1)^24
def bCap (n t : ℕ) := 1024*(n+7)^3*(2*(n+3*t+6)+1)^24
def eCap (n t : ℕ) := (2*(n+3*t+6)+1)^8
def cellsCap (n : ℕ) := 4*(2*(n+12)+1)^3

def parametersWork (W : ℕ) :=
  (arrange (witnessEventRows n t) (witnessEventSeed n t) (rationalWitnessEventMatrix A)
    (rationalWitnessEventBias A b w) (64*W+21)).work
def activeWork (W : ℕ) (a : Point) :=
  (arrange (rationalPieceRows n) (.inr (0,false)) (rationalPieceMatrix A)
    (rationalPieceOffsets b a) (localWidth W)).work
def singleWork (W : ℕ) (a : Point) :=
  (arrange (RationalVerifier.rows n 1) (RationalVerifier.seed n 1) (rationalCoverMatrix A)
    (rationalCoverOffsets b 0 (fun _ => a)) (localWidth W)).work
def checks (u : Bin A b w inside) :=
  let a := fun _ : Fin 1 => u.val.1
  let p := fun _ : Fin 1 => rationalPieceBase A b u.val.1 u.val.2
  reachRelationChecks (CellFlags.edge listedPointFace (RationalVerifier.ambient inside (0 : Fin 1)))
    (RationalVerifier.anchor A b 0 a p 0)

include hf in
theorem parameter_cost (h : Bounded A b w W) :
    parametersWork A b w W ≤ arrangementTime (eCap n t) (64*W+21) := by
  have hm := rationalWitnessEventMatrix_matches (W:=Fin t) A f hf
  exact (arrangement_cost _ _ _ _ (witnessEventLinear f) (fun r k => congrFun (congrFun hm r) k)
    ((Nat.le_succ _).trans (witnessEventRows_length n t))
    (rationalWitnessEventMatrix_bits A W h.planes)
    (rationalWitnessEventBias_bits A b w W h.planes h.bias h.points)).1

include hf in
theorem active_cost (h : Bounded A b w W) (a) (ha : a ∈ rationalWitnessParameters A b w) :
    activeWork A b W a ≤ arrangementTime (n+6) (localWidth W) := by
  have hm := rationalPieceMatrix_matches A f hf
  have j := rationalWitnessParameters_bits A b w _ h.planes h.bias h.points a ha
  exact (arrangement_cost _ _ _ _ (piecePlanes f) (fun i k => congrFun (congrFun hm i) k)
    (rationalPieceRows_length n).le
    (fun i k => (rationalPieceMatrix_bits A _ h.planes i k).mono (le_max_left W (params W+1)))
    (rationalPieceOffsets_bits b a _ _ h.bias j)).1

include hf in
theorem single_cost (h : Bounded A b w W) (u : Bin A b w inside) :
    singleWork A b W u.val.1 ≤ arrangementTime (n+12) (localWidth W) ∧
    checks A b w inside u ≤ 2*(cellsCap n)^3 ∧
    ∀ k, RatBits (rationalPieceBase A b u.val.1 u.val.2 k) (616*localWidth W+248) := by
  have hm := rationalCoverMatrix_matches (I:=Fin 1) A f hf
  have z := (rationalWitnessBuckets_mem_iff A b w inside _ _).mp u.property
  have j := rationalWitnessParameters_bits A b w _ h.planes h.bias h.points _ z.1
  have r : (RationalVerifier.rows n 1).length = n+12 := by rw [RationalVerifier.rows_length]
  refine ⟨?_,?_,rationalPieceBase_bits A b _ _ _ _ h.planes h.bias j⟩
  · exact (arrangement_cost _ _ _ _ (coverPlanes f) (fun i k => congrFun (congrFun hm i) k)
      r.le (fun i k => (rationalCoverMatrix_bits A _ h.planes i k).mono (le_max_left W (params W+1)))
      (rationalCoverOffsets_bits b 0 (fun _ : Fin 1 => u.val.1) _ (params W) h.bias
        (fun _ => ratBits_zero _) (fun _ => j))).1
  have l : Fintype.card (RationalVerifier.Cells A b 0 (fun _ : Fin 1 => u.val.1)) ≤ cellsCap n := by
    unfold RationalVerifier.Cells ListedPointCell
    rw [Fintype.card_coe]
    apply (listedArrangementPoints_card _ _ _ _ (coverPlanes f)
      (fun i k => congrFun (congrFun hm i) k)).trans
    rw [r]; exact le_rfl
  unfold checks
  apply (reachRelationChecks_le _ _).trans
  exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left l _)

end SmallCover.Draft.History
