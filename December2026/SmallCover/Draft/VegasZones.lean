import SmallCover.Draft.VegasBudgets
import SmallCover.Draft.VegasBatch
import SmallCover.Draft.MeshQuery

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 280000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

open Scan
def zones (M : Fin n → Triple) :=
  (scan (meshLo M) (meshHi M)).filter (fun z =>
    rationalOccupiedFlag (ratA M) (ratB M) (inside M) (rationalGridCorner z) = true)

theorem zone_iff (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M) (z : Grid3) :
    z ∈ zones M ↔ z ∈ occupiedGrid P := by
  have eq : RationalInputRegion (ratB M) (inside M) (f M) = P := table_exact T co inc
  have e := rational_scan (ratA M) (ratB M) (inside M) (f M) (rat_forms M)
    (l:=meshLo M) (u:=meshHi M) (by rw [eq]; exact mesh_box T co) z
  rwa [eq] at e

end SmallCover.Draft.Vegas

