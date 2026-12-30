import SmallCover.Draft.ConnectedCharge
import SmallCover.Draft.PolygonOverlay

/-! End-to-end connected local solver, relative to a general planar overlay, bounded-expansion model checking and the stated planar theorems. The bound uses a fixed polynomial exponent in the binary input length. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Grid Grid.DistrictData Exchange Density Finset Set Ray
variable {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}
  {n B M q : ℕ} {P : Set Plane} {E : Fin n → Edge} {a : Origin}

def connectedTime (F : LineOverlay Polygon) (mc : ModelChecking) (n B M q b : ℕ) :=
  let u := overlayBound F n (localBits B q) (M*q) q
  bitCharge (localBits B q+M*q+q+64) (64*(n+M*q+2*q+1)) + u +
    connectedBudget mc M q b u

def tileXY (a : Origin) (q : ℕ) (P : Set Plane) := polyXY (localSet a q P)
def physicalCover (P : Set XY) (M q : ℕ) (S : Finset (District P M q)) :=
  closure (interior P ∩ district (M*q)) ⊆ ⋃ i ∈ S, i.val

theorem connected_local (F : LineOverlay Polygon) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (inp : Presented E P) (hp : Polygon (tileXY a q P)) (he : EdgeHeight E B)
    (ha : originBits a B) (hq : 0 < q) (pos : 0 < γ) (le : γ ≤ 1) (M : ℕ) :
    let Q := tileXY a q P
    let b := ⌈c/γ^2⌉₊
    let D := F.build (localList a q E) (cuts (M*q) q)
    let A := read D.val.2 (M*q) q
    let u := overlayBound F n (localBits B q) (M*q) q
    ∃ (_inst : Fintype (District Q M q)) (name : District Q M q → Mask D.val.1)
      (S : Finset (District Q M q)) (w : ℕ),
      Function.Injective name ∧ Finset.univ.image name = A.masks ∧
      (fun s => Finset.image name s) '' rows Q (district (M*q)) q = (↑A.tuples : Set _) ∧
      efficient mc (rows Q (district (M*q)) q) ((q+1)^2) b (u*(M*q+q)^2) u S w ∧
      bitCharge (localBits B q+M*q+q+64) (64*(n+M*q+2*q+1)) + D.work +
        (A.databaseWork (M*q) q+w) ≤ connectedTime F mc n B M q b ∧
      physicalCover Q M q S ∧ ∀ U, physicalCover Q M q U → (S.card:ℝ) ≤ (1+γ)*U.card := by
  intro Q b D A u
  have hb := scale_boundary h a hq
  have z := read_cost F hb hp (scale_height he ha q) (M*q) q
  let G : A.Geometry Q (M*q) q := fromDiagram (F.correct hb (inp.scale a hq) hp (cuts (M*q) q))
  letI : Fintype (District Q M q) := (family_finite G.cells q (district (M*q))).fintype
  obtain ⟨inj,eq,rowsEq,S,w,trace,cost,cov,approx⟩ :=
    connected_search (M:=M) (q:=q) mc pub ht G hp (regular_xy hb) pos le z.2
  exact ⟨inferInstance,code G,S,w,inj,eq,rowsEq,trace,
    Nat.add_le_add (Nat.add_le_add_left z.1 _) cost,cov,approx⟩

end SmallCover.Draft.Logic
