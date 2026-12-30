import SmallCover.Draft.PaidMarks
import SmallCover.Draft.ScanBits

/-! A complete costed scan from the rational triangles. Its only point-location premise is the transverse parity theorem for an embedded mesh. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Grid Events Finset Set
variable {n B : ℕ} {M : Fin n → Triple} {P : Set Point3}
def tasks (M : Fin n → Triple) (B : ℕ) (z : Grid3) (i : Fin n) : Pair 6 5 :=
  ⟨boxRows (M i) z,verticalRows B z (M i)⟩
theorem mark_agrees (M : Fin n → Triple) (B : ℕ) (z : Grid3) :
    (answer (tasks M B z)).val = mark3 M B z := by
  rw [answer_spec]
  rfl

variable [NeZero n]
/-- Read the extrema on all three axes, compare and round, then initialize
the three nested counters. The quadratic term permits even pairwise
duplicate elimination for the extrema lists. One dyadic denominator is
printed by a one followed by 27B+5 zeroes. Each scan step advances the
counters, computes the sample and emits up to three integers. -/
def setup (n B : ℕ) := 3*(3*n+1)^2 + 80*(n+B+1)
def scanProgram (M : Fin n → Triple) (B : ℕ) : Run (Finset Grid3) :=
  let run := fun z => answer (tasks M B z)
  ⟨(cells M).filter (fun z => (run z).val = true),
    setup n B + ∑ z ∈ cells M, ((run z).work + 64)⟩

def scanWidth (n B : ℕ) := 2*digits (testWidth B) + n + 64
def scanTime (n B k : ℕ) :=
  bitCharge (scanWidth n B) (setup n B + (2*k+2)^3 * (markBudget n+64))

theorem scan_correct (T : Triangulated M P) (h : inputHeight M B)
    (crossing : VerticalParity M P) (co : IsCompact P) (z : Grid3) :
    z ∈ (scanProgram M B).val ↔ z ∈ occupiedGrid P := by
  simp only [scanProgram,mark_agrees]
  exact occupied_iff T h crossing co z

theorem scan_time {F : Type} (T : Triangulated M P) (h : inputHeight M B)
    (co : IsCompact P) (conn : IsPreconnected (interior P))
    (O : Finset F) (corner : F → Point3) (cov : Covers (fun c x => x ∈ unitCube (corner c)) P O) :
    bitCharge (scanWidth n B) (scanProgram M B).work ≤ scanTime n B O.card := by
  have r : (cells M).card ≤ (2*O.card+2)^3 := by
    rw [cells_eq]
    exact mesh_scan_size T co conn O corner cov
  apply bitCharge_mono le_rfl
  apply Nat.add_le_add_left
  apply (sum_le_sum (s:=cells M) (g:=fun _ => markBudget n+64)
    (fun z hz => Nat.add_le_add_right
      (answer_cost (tasks M B z) (spatial_program_bounds h hz)) 64)).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ r

theorem spatial_listing {F : Type} (T : Triangulated M P) (h : inputHeight M B)
    (crossing : VerticalParity M P) (co : IsCompact P) (conn : IsPreconnected (interior P))
    (O : Finset F) (corner : F → Point3) (cov : Covers (fun c x => x ∈ unitCube (corner c)) P O) :
    (∀ z, z ∈ (scanProgram M B).val ↔ z ∈ occupiedGrid P) ∧
    (∀ z ∈ cells M, ∀ i, Pair.fits (testWidth B) (tasks M B z i)) ∧
    bitCharge (scanWidth n B) (scanProgram M B).work ≤ scanTime n B O.card :=
  ⟨scan_correct T h crossing co,fun _ hz => spatial_program_bounds h hz,
    scan_time T h co conn O corner cov⟩

end SmallCover.Draft.Ray
