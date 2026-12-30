import SmallCover.Draft.PieceReading

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Material
set_option maxHeartbeats 2200000
set_option maxRecDepth 3000

open Set Grid Scheme Events Exchange Density Relation
open Ray Logic Planar Reuse Lattice Reuse.Template Scheme.Citations

/-! Preserve the selected shift, records, decoded sets, prices and
benchmarks. Only the output guarantee is strengthened. -/
theorem upgrade {W : Type} {F : Counter} {n B M q K : ℕ} {E : Fin n → Edge}
    {s : Shift M} {R : Records n M q W} {legal strict : Set XY → Prop}
    {X : Set XY} {get : At W → Set XY} {bench : ∀ k : ℕ, (Fin k → XY) → Prop} {η : ℝ}
    (r : report F E B q K s R legal X get bench η)
    (g : ∀ j, legal (get j) → strict (get j)) :
    report F E B q K s R strict X get bench η := by
  obtain ⟨a,b,c,d,e,⟨m,u⟩,f,v⟩ := r
  exact ⟨a,b,c,d,e,⟨fun j h => g _ (m j h),u⟩,f,v⟩

def DiscoOutput (F : Counter) : Prop :=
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
      report F E B q K' s (R s) (Group (polyXY P) (1+δ)) (polyXY P)
        (readBox (polyXY P) z s) (fun _ => boxes (polyXY P)) η

def ConnectedOutput (F : Counter) (Fo : Stretch.FixedClass) (C : ℕ) : Prop :=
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
      report F E B q cap s (R s) (Piece (polyXY P) (1+δ)) (polyXY P)
        (readPart z s (decodeJob E P B q s)) (fun _ => joined (polyXY P)) η

theorem disco_output (Bv : Barvinok) : DiscoOutput Bv.counter := by
  obtain ⟨d,h⟩ := disco_eptas Bv.counter
  refine ⟨d,?_⟩
  intro n B E P η δ b pr co inc size u v w x
  obtain ⟨m,z,t,y,r⟩ := h b pr co inc size u v w x
  exact ⟨m,z,t,y,upgrade r (fun i g => disconnected (output_box b pr z _ i) g
    (co.image xy.continuous).isClosed)⟩

/-- Section 7 with the polyhedral output condition of the paper.
The benchmark family can still use arbitrary real eligible open sets. -/
theorem planar (Bv : Barvinok) (Fo : Stretch.FixedClass)
    {c : ℝ} (ov : UnitOverlay Proper) (exc : ExchangeInput c)
    (supp : IntersectionSupport) (ht : AlmostEuler) :
    DiscoOutput Bv.counter ∧ ConnectedOutput Bv.counter Fo ⌈c⌉₊ := by
  obtain ⟨d,eff,h⟩ := (section_seven Bv Fo ov exc supp ht).2
  refine ⟨disco_output Bv,d,eff,?_⟩
  intro n B E P η δ b pr co inc size u v w x p
  obtain ⟨hp,m,z,R,g,t,r⟩ := h b pr co inc size u v w x p
  exact ⟨hp,m,z,R,g,t,upgrade r (fun i a => connected (output_connected E P B z _ i)
    a (co.image xy.continuous).isClosed)⟩

end SmallCover.Draft.Material
