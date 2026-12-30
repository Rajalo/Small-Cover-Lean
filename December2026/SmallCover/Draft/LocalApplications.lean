import SmallCover.Draft.SolutionArchive
import SmallCover.Draft.OverlayWork
import SmallCover.Draft.PlanarCrossing

/-! Lemmas 36 and 38 with both the overlay and its parity proof instantiated. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Grid Grid.DistrictData Exchange Density Finset Set Ray
variable {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}
  {n B M q : ℕ} {P : Set Plane} {E : Fin n → Edge} {a : Origin}

theorem embedded_local (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (pr : Reuse.proper E) (co : IsCompact P) (inc : EdgeIncidence E) (hp : Polygon (tileXY a q P)) (he : EdgeHeight E B)
    (ha : originBits a B) (hq : 0 < q) (pos : 0 < γ) (le : γ ≤ 1) (M : ℕ) :
    let F := OverlayProof.verified Polygon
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
      physicalCover Q M q S ∧ ∀ U, physicalCover Q M q U → (S.card:ℝ) ≤ (1+γ)*U.card :=
  connected_local (OverlayProof.verified Polygon) mc pub ht h ⟨co,polygon_parity h co inc,pr⟩ hp he ha hq pos le M

end SmallCover.Draft.Logic

namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Density Lattice Template DistrictData
variable {n B q M : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane}
  {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}

theorem embedded_table (F : Counter) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (co : IsCompact P) (inc : EdgeIncidence E) (pr : proper E) (he : EdgeHeight E B)
    (hs : isShift s M) (hq : 0 < q) (pos : 0 < γ) (le : γ ≤ 1)
    (hp : ∀ a : Origin, Polygon (tileXY a q P)) (r : Seed n M q) :
    let O := OverlayProof.verified Polygon
    let T := shiftModel E s B M q
    let H := frame B M
    let w := placeWidth B M
    let u := overlayBound O n (localBits w q) (M*q) q
    let b := ⌈c/γ^2⌉₊
    let K' := u+(M*q+q)^2+u*(M*q+q)^2
    let budget := connectedTime O mc n w M q b
    let Q := fun k => tileXY (originFor F E s B M q k) q P
    let L := T.live F H r
    let j := linesSize n M q
    T.charge F H (B+M+2) (eventWidth B M q) K' r (fun _ => budget) ≤
      shiftTime F j (B+M+2) (eventWidth B M q) K' budget ∧
    ∃ (R : ∀ k, Finset (District (Q k) M q)) (saved : Word n M q → Finset (Token n (M*q) q)),
      (∀ k ∈ L, resultAt mc b u M q (Q k) (R k) γ ∧ (saved k).card = (R k).card) ∧
      (∑ k ∈ L, entriesCost j (saved k).card) ≤ keyCap j * entriesCost j (u*(M*q+q)^2) ∧
      (∑ k ∈ L, T.multiplicity F H k * (saved k).card) =
        (∑ t ∈ origins H, (saved (T.index t)).card) ∧
      ∀ t ∈ origins H, T.index t ∈ L ∧ delivers E s P M q H t (saved (T.index t)) ∧
        ∀ V, physicalCover (tileXY (shiftAt s M t) q P) M q V →
          ((saved (T.index t)).card:ℝ) ≤ (1+γ)*V.card :=
  solution_table F (OverlayProof.verified Polygon) mc pub ht h ⟨co,polygon_parity h co inc,pr⟩ pr he hs hq pos le hp r

end SmallCover.Draft.Reuse
