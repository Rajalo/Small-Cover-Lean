import SmallCover.Draft.DiscoScheme
import SmallCover.Draft.ConnectedScheme
import SmallCover.Draft.OverlayWork

/-! Theorem 31. The uniform exponents are chosen before all inputs and both tolerances. A report states the representation bound, the exact count, coverage and approximation for every benchmark. It also checks the one-ticket-per-output bound for expansion. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template Density
variable {Polygon : Set XY → Prop} {K : RegionClass} {c : ℝ}

def dsTime (d n B M q : ℕ) := 2^(d*(M*q^2))*(3*(n+B+1))^d
def scTime (mc : ModelChecking) (d n B M q b : ℕ) :=
  paramCost mc M q b ^ d * (n+B+1)^d

theorem disco_eptas (F : Counter) :
    ∃ d : ℕ, ∀ {n B} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ},
      Boundary E P → proper E → IsCompact P → EdgeIncidence E → EdgeHeight E B →
      0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      let M := spanTiles η
      let q := density δ
      let K' := (M*q+q)^2
      let R := fun s : Shift M => sweepRecords F E B q s
      ∃ (m : 0 < M) (z : 0 < q),
      let s := purchase m (score F E B q R)
      (M:ℝ)*q^2 ≤ 36/(η*δ^2) ∧
      costAll F E B q K' (M:=M) (sweepBill F E B q) +
        perJob F (linesSize n M q) (B+M+2) (eventWidth B M q) ≤ dsTime d n B M q ∧
      report F E B q K' s (R s) (disco (polyXY P) (1+δ)) (polyXY P)
        (readBox (polyXY P) z s) (fun _ => boxes (polyXY P)) η := by
  obtain ⟨d,g⟩ := ds_growth F
  refine ⟨d,?_⟩
  intro n B E P η δ h pr co inc he p le v r M q K' R
  obtain ⟨m,z,a,b,arg⟩ := parameters p le v r
  obtain ⟨bill,_,sol⟩ := disco_scheme F h pr co inc he p le m a z b
  exact ⟨m,z,arg,(Nat.add_le_add bill le_rfl).trans (g ⟨n,B,M,q,m,z,0⟩),sol⟩

theorem connected_eptas (F : Counter) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler) :
    ∃ d : ℕ, ∀ {n B} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ} (h : Boundary E P)
      (pr : proper E) (co : IsCompact P) (inc : EdgeIncidence E),
      EdgeHeight E B → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 →
      let M := spanTiles η
      let q := density δ
      let b := ⌈c/(η/4)^2⌉₊
      let O := OverlayProof.verified Polygon
      let inp : Presented E P := ⟨co,polygon_parity h co inc,pr⟩
      let cap := maxRows O n B M q
      let time := localCap O mc n B M q b
      ∀ hp : ∀ a, Polygon (tileXY a q P),
      ∃ (m : 0 < M) (z : 0 < q) (R : Shift M → Book n M q),
      let s := purchase m (score F E B q R)
      (∀ w, generated F O mc B w (η/4) c h inp z hp (R w)) ∧
      costAll F E B q cap (M:=M) (fun _ _ => time) +
        perJob F (linesSize n M q) (B+M+2) (eventWidth B M q) ≤ scTime mc d n B M q b ∧
      report F E B q cap s (R s) (Good (polyXY P) (1+δ)) (polyXY P)
        (readPart z s (decodeJob E P B q s)) (fun _ => joined (polyXY P)) η := by
  obtain ⟨d,g⟩ := sc_growth F (OverlayProof.verified Polygon) mc
  refine ⟨d,?_⟩
  intro n B E P η δ h pr co inc he p le v r M q b O inp cap time hp
  obtain ⟨m,z,a,w,_⟩ := parameters p le v r
  obtain ⟨R,made,bill,_,sol⟩ := connected_scheme F O mc pub ht h inp pr co he p le m a z w hp
  exact ⟨m,z,R,made,(Nat.add_le_add bill le_rfl).trans (g ⟨n,B,M,q,m,z,b⟩),sol⟩

end SmallCover.Draft.Scheme
