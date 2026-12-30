import SmallCover.Draft.PlanarCrossing
import SmallCover.Draft.SweepExponent

/-! The polygon program now needs only the boundary incidence convention. The same executable result enjoys both the exact optimum and the explicit bit charge. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Ray Planar
open Planar
variable {n B q M : ℕ} {E : Fin n → Edge} {P : Set Plane} {a : Origin}

theorem embedded_sweep (h : Boundary E P) (co : IsCompact P) (inc : EdgeIncidence E)
    (he : EdgeHeight E B) (ha : originBits a B) (hq : 0 < q) (hm : 0 < M) :
    let R := tileProgram E a B (M*q) q
    serves (localSet a q P) R.val ∧
    (∀ V : Selection (M*q) q, serves (localSet a q P) V → R.val.card ≤ V.card) ∧
    bitCharge (sweepWidth n B (M*q) q) R.work ≤ uniformTime n B M q := by
  have parity := polygon_parity h co inc
  obtain ⟨g,v⟩ := tile_optimal h parity he ha hq (M*q)
  exact ⟨g,v,(tile_time h parity he ha hq _).trans (tile_exponent _ _ hm hq)⟩

end SmallCover.Draft.Scheme
