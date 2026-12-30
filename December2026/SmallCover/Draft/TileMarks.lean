import SmallCover.Draft.PaidMarks
import SmallCover.Draft.PlanarBits

/-! Initialize an N by N table of marks from the original polygon at an integral origin. The linear coordinate conversion is shared by every query. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Finset Planar
variable {n B : ℕ} {E : Fin n → Edge} {P : Set Plane}
def batch2 (E : Fin n → Edge) (B N i j : ℕ) (k : Fin n) : Pair 4 3 :=
  ⟨segmentBox (E k) i j,localRay (E k) (B+N) i j⟩
def markTable (E : Fin n → Edge) (B N : ℕ) : Run (ℕ → ℕ → Bool) :=
  let run := fun i j => answer (batch2 E B N i j)
  ⟨fun i j => (run i j).val,
    64*(B+N+n+1) + ∑ j ∈ range N, ∑ i ∈ range N, ((run i j).work+64)⟩
def initialCost (n B N : ℕ) := 64*(B+N+n+1) + N*(N*(markBudget n+64))

theorem markTable_spec (D : Boundary E P) (cross : PolygonParity E P) (he : EdgeHeight E B)
    (N i j : ℕ) : (markTable E B N).val i j = true ↔ marked (interior P) i j := by
  have s : EdgeHeight E (B+N) := fun k v r => (he k v r).mono (by omega)
  simp only [markTable,answer_spec]
  exact mark2_iff D s cross i j

theorem markTable_cost (he : EdgeHeight E B) (N : ℕ) :
    (markTable E B N).work ≤ initialCost n B N := by
  apply Nat.add_le_add_left
  apply (sum_le_sum (s:=range N) (g:=fun _ => N*(markBudget n+64)) ?_).trans
  · simp [sum_const]
  intro j hj
  apply (sum_le_sum (s:=range N) (g:=fun _ => markBudget n+64) ?_).trans
  · simp [sum_const]
  intro i hi
  exact Nat.add_le_add_right (answer_cost (batch2 E B N i j)
    (planar_program_bounds he (mem_range.mp hi) (mem_range.mp hj))) 64

def prepareTile (E : Fin n → Edge) (a : Origin) (B q N : ℕ) :=
  markTable (localList a q E) (localBits B q) N

theorem prepareTile_spec (D : Boundary E P) (cross : PolygonParity E P) (he : EdgeHeight E B)
    {a : Origin} (ha : originBits a B) {q : ℕ} (hq : 0 < q) (N i j : ℕ) :
    (prepareTile E a B q N).val i j = true ↔ marked (interior (localSet a q P)) i j :=
  markTable_spec (scale_boundary D a hq) (scale_parity cross a hq) (scale_height he ha q) N i j

theorem prepareTile_cost (he : EdgeHeight E B) {a : Origin} (ha : originBits a B) (q N : ℕ) :
    (prepareTile E a B q N).work ≤ initialCost n (localBits B q) N :=
  markTable_cost (scale_height he ha q) N

end SmallCover.Draft.Ray
