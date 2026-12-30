import SmallCover.Draft.PlanarParameters
import SmallCover.Draft.IntersectionSupport

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2200000

open Set Grid Events Exchange Density Relation

open Ray Logic Planar Reuse Lattice Reuse.Template

def DisconnectedClaim (F : Counter) : Prop :=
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
        (readBox (polyXY P) z s) (fun _ => boxes (polyXY P)) η

def ConnectedClaim (F : Counter) (Fo : Stretch.FixedClass) (C : ℕ) : Prop :=
  let mc := Fo.checker
  ∃ d : ℕ, Computable₂ (scFactor Fo C d) ∧
      ∀ {n B} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ} (h : Boundary E P)
      (pr : proper E) (co : IsCompact P) (inc : EdgeIncidence E),
      EdgeHeight E B → 0 < η → η ≤ 1 → 0 < δ → δ ≤ 1 → Polygon (polyXY P) →
      let M := spanTiles η
      let q := density δ
      let b := ⌈(C:ℝ)/(η/4)^2⌉₊
      let O := OverlayProof.verified Polygon
      let inp : Presented E P := ⟨co,polygon_parity h co inc,pr⟩
      let cap := maxRows O n B M q
      let time := localCap O mc n B M q b
      ∃ (hp : ∀ a, Polygon (tileXY a q P)) (m : 0 < M) (z : 0 < q) (R : Shift M → Book n M q),
      let s := purchase m (score F E B q R)
      (∀ w, generated F O mc B w (η/4) (C:ℝ) h inp z hp (R w)) ∧
      costAll F E B q cap (M:=M) (fun _ _ => time) +
        perJob F (linesSize n M q) (B+M+2) (eventWidth B M q) ≤
          scFactor Fo C d (density η) q * (n+B+1)^d ∧
      report F E B q cap s (R s) (Good (polyXY P) (1+δ)) (polyXY P)
        (readPart z s (decodeJob E P B q s)) (fun _ => joined (polyXY P)) η

theorem with_parameters (Bv : Barvinok) (Fo : Stretch.FixedClass)
    {c : ℝ} (ov : UnitOverlay Proper) (exc : ExchangeInput c)
    (supp : IntersectionSupport) (ht : AlmostEuler) :
    ConnectedClaim Bv.counter Fo ⌈c⌉₊ := by
  obtain ⟨d,_,sol⟩ := uniform Bv Fo ov (raise_constant exc) (to_square_support supp) ht
  refine ⟨d,effective_factor Fo _ d,?_⟩
  intro n B E P η δ h pr co inc size u v w x p
  obtain ⟨hp,m,z,R,g,t,r⟩ := sol h pr co inc size u v w x p
  exact ⟨hp,m,z,R,g,t.trans (sc_estimate Fo u _ d n B _),r⟩

/-- Theorem 31. The two bounds share a single integer-point counter.
The disconnected argument is independent of every other reference. -/
theorem section_seven (Bv : Barvinok) (Fo : Stretch.FixedClass)
    {c : ℝ} (ov : UnitOverlay Proper) (exc : ExchangeInput c)
    (supp : IntersectionSupport) (ht : AlmostEuler) :
    DisconnectedClaim Bv.counter ∧ ConnectedClaim Bv.counter Fo ⌈c⌉₊ :=
  ⟨disco_eptas _,with_parameters Bv Fo ov exc supp ht⟩

end SmallCover.Draft.Scheme.Citations
