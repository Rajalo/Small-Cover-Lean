import SmallCover.Draft.UnitRepresentation
import SmallCover.Draft.SupportSquares

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events
open Exchange Density Relation

/-- Discrete local exchange in the form with a real-valued size bound. -/
def ExchangeInput (c : ℝ) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (R : I → Set XY), Proper I R →
    ∀ Y : Set XY, Y.Finite → ∀ (A B : Finset I), hits R Y A → hits R Y B →
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 → (1+γ)*B.card ≤ (A.card:ℝ) → 0 < A.card →
      ∃ Z W : Finset I, Z ⊆ A ∧ W ⊆ B ∧ (Z.card:ℝ) ≤ c/γ^2 ∧
        W.card < Z.card ∧ hits R Y ((A \ Z) ∪ W)

variable {c : ℝ}
theorem discrete (h : ExchangeInput c) : DiscreteExchange Proper c := by
  intro I _ _ R g Y f A B l r γ p q gt
  have z : (0:ℝ) < A.card := lt_of_le_of_lt (by positivity) gt
  obtain ⟨Z,W,a,b,s,t,v⟩ := h R g Y f A B l r γ p q gt.le (by exact_mod_cast z)
  exact ⟨Z,W,a,b,by exact_mod_cast s.trans (Nat.le_ceil _),t,v⟩

theorem papers (ov : UnitOverlay Proper) (exc : ExchangeInput c) (supp : SquareSupport) :
    PlanarResults Polygon Proper c :=
  ⟨hereditary,represent_unit ov,support (finite supp),discrete exc⟩

theorem local_support (ov : UnitOverlay Proper) (exc : ExchangeInput c) (supp : SquareSupport)
    {P U : Set XY} {q : ℕ} [Fintype (Local P U q)] (hp : Polygon P) (T : Cells P) :
    PlaneSupports (rows P U q) ∧ ExchangeBound (rows P U q) c :=
  district_support (papers ov exc supp) hp T hp.reg

open Ray Logic Planar Reuse Lattice Reuse.Template

/-- A single original-domain hypothesis. The polygon convention is
unchanged by translation to any tile and the change of length unit. -/
theorem connected (F : Counter) (mc : ModelChecking)
    (ov : UnitOverlay Proper) (exc : ExchangeInput c) (supp : SquareSupport) (ht : AlmostEuler) :
    ∃ d : ℕ, ∀ {n B} {E : Fin n → Edge} {P : Set Plane} {η δ : ℝ} (h : Boundary E P)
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
  obtain ⟨d,alg⟩ := connected_eptas F mc (papers ov exc supp) ht
  refine ⟨d,?_⟩
  intro n B E P η δ h pr co inc e u v j k pol
  have z := (parameters u v j k).2.1
  exact ⟨transformed pol z,alg h pr co inc e u v j k (transformed pol z)⟩

end SmallCover.Draft.Scheme.Citations
