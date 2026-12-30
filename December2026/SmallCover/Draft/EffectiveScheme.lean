import SmallCover.Draft.CountingInput
import SmallCover.Draft.EffectiveCheck

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events

open Density Exchange Ray Logic Planar Reuse Lattice Reuse.Template
variable {c : ℝ}

/-- No class or growth rate is selected separately at each rank. The
parameter factor on the three integer parameters is computable. -/
theorem uniform (Bv : Barvinok) (Fo : Stretch.FixedClass)
    (ov : UnitOverlay Proper) (exc : ExchangeInput c) (supp : SquareSupport) (ht : AlmostEuler) :
    let F := Bv.counter
    let mc := Fo.checker
    ∃ d : ℕ, (Computable fun t : ℕ × ℕ × ℕ => paramCost mc t.1 t.2.1 t.2.2 ^ d) ∧ ∀ {n B} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ} (h : Boundary E P)
      (pr : proper E) (co : IsCompact P) (inc : EdgeIncidence E),
      EdgeHeight E B → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → Polygon (polyXY P) →
      let M := spanTiles η
      let q := density δ
      let b := ⌈c/(η/4)^2⌉₊
      let O := OverlayProof.verified Polygon
      let inp : Presented E P := ⟨co,polygon_parity h co inc,pr⟩
      let cap := maxRows O n B M q
      let time := localCap O mc n B M q b
      ∃ (hp : ∀ a, Polygon (tileXY a q P)) (m : 0 < M) (z : 0 < q) (R : Shift M → Book n M q),
      let s := purchase m (score F E B q R)
      (∀ w, generated F O mc B w (η/4) c h inp z hp (R w)) ∧
      costAll F E B q cap (M:=M) (fun _ _ => time) +
        perJob F (linesSize n M q) (B+M+2) (eventWidth B M q) ≤ scTime mc d n B M q b ∧
      report F E B q cap s (R s) (Good (polyXY P) (1+δ)) (polyXY P)
        (readPart z s (decodeJob E P B q s)) (fun _ => joined (polyXY P)) η := by
  intro F mc
  obtain ⟨d,g⟩ := connected F mc ov exc supp ht
  exact ⟨d,Fo.parameter d,g⟩

end SmallCover.Draft.Scheme.Citations
