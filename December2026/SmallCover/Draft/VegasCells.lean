import SmallCover.CodeSearchHistory
import SmallCover.Draft.VegasSample
import SmallCover.Draft.TriangleHistory

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

/-! Translating changes only the offsets. The sign table and the
normal matrix are read directly from the original triangles. -/

def displacement (M : Fin n → Triple) (z : Grid3) (i : Fin n) : ℚ :=
  (shiftedOffset (planeRows M) (planeBias M) z i:ℚ)

abbrev body (M : Fin n → Triple) (z : Grid3) :=
  History.Solid (f M) (displacement M z) (inside M)
abbrev label (M : Fin n → Triple) (B : ℕ) (z : Grid3) :=
  History.Code (f M) (displacement M z) (inside M) (candidateDenominator n (27*B+5))
def hits (M : Fin n → Triple) (B : ℕ) (z : Grid3) (u : label M B z) (x : Point3) :=
  x ∈ encodedPiece u
def demand (M : Fin n → Triple) (z : Grid3) := gridDemand (body M z) 0

def verify (M : Fin n → Triple) (B : ℕ) (z : Grid3) (i : Guess n) :
    SampleVerifier (hits M B z) (demand M z) (amount i) :=
  codeSampleVerifier (ratA M) (displacement M z) (inside M) (f M) (rat_forms M)

omit [NeZero n] in
theorem displaced (M : Fin n → Triple) (z : Grid3) :
    (fun j => (displacement M z j : ℝ)) =
    fun j => (shiftedOffset (planeRows M) (planeBias M) z j:ℝ) := by
  ext; simp [displacement]

theorem translate (T : Triangulated M P) (co : IsCompact P) (a : FaceIncidence M) (z : Grid3) :
    body M z = localRegion P (gridCorner z) := by
  rw [← table_exact T co a]
  unfold body History.Solid
  rw [displaced,shiftedOffset_cast _ _ _ (integerSpatialForms_matrix _)]
  ext x
  have shift : (Homeomorph.addRight (gridCorner z)) x = x + gridCorner z := rfl
  simp only [signRegion,localRegion,mem_preimage,shift,mem_setOf_eq,
    affineValue,map_add,ratB,Rat.cast_intCast,f,add_assoc,add_comm,add_left_comm]

theorem shift_demand (T : Triangulated M P) (co : IsCompact P) (a : FaceIncidence M)
    (z : Grid3) (x : Point3) : x - gridCorner z ∈ demand M z ↔ x ∈ gridDemand P z := by
  rw [demand,translate T co a]
  have u : gridCorner 0 = 0 := by simp [gridCorner]
  unfold gridDemand
  rw [u]
  exact gridDemand_sub_iff P z x

theorem patterns (M : Fin n → Triple) (B : ℕ) (z : Grid3) :
    CubicTraceBound (hits M B z) (demand M z) 6912 n := by
  have g := signRegion_cubicTraceBound (f M) (fun j => (displacement M z j:ℝ))
    (fun σ => inside M σ = true) (fun c : label M B z => encodedCorner c)
    (fun c => encodedBase c) (demand M z)
  rw [Fintype.card_fin] at g
  exact g

def roundLimit (n B : ℕ) := 10+3*(n+7)+4*precision n B + 1
theorem bounded_rounds (M : Fin n → Triple) (B : ℕ) (z : Grid3) :
    rounds (label M B z) ≤ roundLimit n B := by
  apply (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp
  have g := encodedCandidate_card_le_pow_two (f M) (fun j => (displacement M z j:ℝ))
    (body M z) (precision n B)
  rw [Fintype.card_fin] at g
  rw [roundLimit,pow_succ,mul_comm 2]
  exact Nat.mul_le_mul_right _ g

end SmallCover.Draft.Vegas

