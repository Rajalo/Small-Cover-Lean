import SmallCover.Draft.MeshHeights
import SmallCover.Draft.MeshQuery

/-! The global approximation and the occupied-cell scan use the same rational triangular boundary. The approximation theorem itself takes no sign-classification or sampling assumption. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000

open Set Grid Scan
variable {n : ℕ} {M : Fin n → Triple} {P : Set Point3} {Piece : Type} [DecidableEq Piece]
theorem mesh_global (T : Triangulated M P) {B : ℕ} (ht : inputHeight M B)
    (Q : Piece → Set Point3) (corner : Piece → Point3) (O : Finset Piece)
    (hcover : Covers (fun c x => x ∈ Q c) P O)
    (hregular : ∀ c ∈ O, closure (interior (Q c)) = Q c)
    (hconn : ∀ c ∈ O, IsConnected (interior (Q c)))
    (hsub : ∀ c ∈ O, Q c ⊆ P) (hsmall : ∀ c ∈ O, Q c ⊆ unitCube (corner c)) :
    ∃ Z : Finset Grid3, (∀ z, z ∈ Z ↔ z ∈ occupiedGrid P) ∧ Z.card ≤ 8*O.card ∧
      ∃ S : Finset (GlobalGridCandidate (planeRows M) (planeBias M)
        (integerSpatialForms (planeRows M)) P (candidateDenominator (Fintype.card (Fin n)) (27*B+5)) Z),
        Covers (fun c x => x ∈ globalGridPiece c) P S ∧
        (S.card : ℝ) ≤ coverApproxFactor (Fintype.card (Fin n)) * O.card := by
  exact global_encoded_cover_of_regular_pieces (planeRows M)
    (planeBias M) _ (integerSpatialForms_matrix _) P T.regular T.cellwise (27*B+5)
    (fun i j => by exact_mod_cast (plane_height ht i).1 j) Q corner O hcover hregular hconn hsub hsmall

omit [DecidableEq Piece] in
theorem mesh_scan_size [NeZero n] (T : Triangulated M P) (co : IsCompact P)
    (conn : IsPreconnected (interior P)) (O : Finset Piece) (corner : Piece → Point3)
    (cov : Covers (fun c x => x ∈ unitCube (corner c)) P O) :
    (scan (meshLo M) (meshHi M)).card ≤ (2*O.card+2)^3 := by
  have pc : IsPreconnected P := T.regular ▸ conn.closure
  exact scan_size (mesh_box T co) pc O corner cov

end SmallCover.Draft.Events
