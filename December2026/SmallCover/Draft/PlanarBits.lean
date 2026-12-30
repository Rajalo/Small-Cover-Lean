import SmallCover.Draft.ScanBits
import SmallCover.Draft.DistrictCoordinates

/-! Bounds for the actual segment rows, uniform in the polygon, tile and cell. This includes scaling by q and subtraction of a binary-encoded origin. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Grid
def segmentBox (e : Edge) (i j : ℕ) : Fin 4 → Cut :=
  ![lower (flat e) 0 i true,upper (flat e) 0 (i+1) true,
    lower (flat e) 1 j true,upper (flat e) 1 (j+1) true]
def segmentRay (e : Edge) (x y : ℚ) : Fin 3 → Cut :=
  ![lower (flat e) 0 x false,upper (flat e) 0 x false,lower (flat e) 1 y true]
variable {n B : ℕ} {E : Fin n → Edge}

theorem flat_size (h : EdgeHeight E B) (k : Fin n) : smallTriple (flat (E k)) B := by
  have s (v : Fin 2) : ∀ j, RatBits (liftEnd (E k v) j) B := by
    intro j
    fin_cases j
    · exact h k v 0
    · exact h k v 1
    exact ratBits_zero _
  intro i j
  fin_cases i
  · exact s 0 j
  · exact s 1 j
  exact s 0 j

theorem nat_size {i N : ℕ} (h : i < N) : RatBits (i:ℚ) N := by
  have e : |(i:ℤ)| ≤ (2:ℤ)^N := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (h.trans (Nat.lt_two_pow_self (n:=N))).le
  simpa using ratBits_integer i N e

def localRay (e : Edge) (B i j : ℕ) :=
  segmentRay e (i+1/(scale B:ℚ)) (j+1/2)
theorem planar_program_bounds (h : EdgeHeight E B) {i j N : ℕ} (a : i < N) (b : j < N)
    (k : Fin n) :
    ready (testWidth (B+N)) (segmentBox (E k) i j) ∧
    ready (testWidth (B+N)) (localRay (E k) (B+N) i j) := by
  have s : smallTriple (flat (E k)) (pointWidth (B+N)) := fun v u =>
    (flat_size h k v u).mono (by unfold pointWidth; omega)
  have x := nat_size a
  have y := nat_size b
  have x' := horizontal (B:=B+N) (x.mono (by omega))
  have y' := midpoint (B:=B+N) (y.mono (by omega))
  constructor
  · refine ⟨by decide,?_⟩
    intro r; fin_cases r
    · exact small_lower s _ (x.mono (by unfold pointWidth; omega)) _
    · exact small_upper s _ ((x.add ratBits_one).mono (by unfold pointWidth; omega)) _
    · exact small_lower s _ (y.mono (by unfold pointWidth; omega)) _
    exact small_upper s _ ((y.add ratBits_one).mono (by unfold pointWidth; omega)) _
  refine ⟨by decide,?_⟩
  intro r; fin_cases r
  · exact small_lower s _ x' _
  · exact small_upper s _ x' _
  exact small_lower s _ y' _

end SmallCover.Draft.Ray
