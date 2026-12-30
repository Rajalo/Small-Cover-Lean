import SmallCover.Draft.SolutionArchive
import SmallCover.Draft.GlobalPurchase
import SmallCover.Draft.ConnectedDegree

/-! The actual saved tokens are the image of a trace of legal first-order decisions. This also gives the comparison against each real benchmark, before averaging over shifts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template Grid.DistrictData Density
variable {n B M q : ℕ} {E : Fin n → Edge} {P : Set Plane} {η c : ℝ}
  {Polygon : Set XY → Prop} {K : RegionClass}
  (F : Counter) (O : LineOverlay Polygon) (mc : ModelChecking)

abbrev Book (n M q : ℕ) := Records n M q (Token n (M*q) q)
def decodeJob (E : Fin n → Edge) (P : Set Plane) (B q : ℕ) (s : Shift M)
    (t : Tile) (w : Token n (M*q) q) :=
  unpackToken E (offset s) P (M*q) M q (frame B M) (encode (frame B M) t) w

def generated (B : ℕ) (s : Shift M) (γ c : ℝ)
    (h : Boundary E P) (inp : Presented E P) (z : 0 < q) (hp : ∀ a, Polygon (tileXY a q P)) (R : Book n M q) :=
  let T := model E B q s
  let H := frame B M
  let u := overlayBound O n (localBits (placeWidth B M) q) (M*q) q
  let o := originFor F E (offset s) B M q
  ∀ k ∈ T.live F H (startKey n M q),
    let D := O.correct (scale_boundary h (o k) z) (inp.scale (o k) z) (hp (o k)) (cuts (M*q) q)
    ∃ S, resultAt mc ⌈c/γ^2⌉₊ u M q (tileXY (o k) q P) S γ ∧
      R k = S.image (tokenAt (t:=T.pick F H k) E (offset s) H D D.sample)

theorem write_shift (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (inp : Presented E P) (pr : proper E) (he : EdgeHeight E B)
    (p : 0 < η) (le : η ≤ 1) (z : 0 < q) (hp : ∀ a, Polygon (tileXY a q P)) (s : Shift M) :
    let T := model E B q s
    let H := frame B M
    let r := startKey n M q
    let cap := maxRows O n B M q
    let time := localCap O mc n B M q ⌈c/(η/4)^2⌉₊
    recordCost F E B q cap s (fun _ => time) ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) cap time ∧
    ∃ R : Book n M q, generated F O mc B s (η/4) c h inp z hp R ∧
      (∀ k ∈ T.live F H r, (R k).card ≤ cap) ∧
      ∀ t ∈ frameTiles H,
        let Y := scene (polyXY P) z s t
        let U := loadRow E B q s R t
        (∀ w ∈ U, decodeJob E P B q s t w ∈ pieces Y q (district (M*q))) ∧
        (closure (interior Y ∩ district (M*q)) ⊆ ⋃ w ∈ U, decodeJob E P B q s t w) ∧
        ∀ V, physicalCover Y M q V → (U.card:ℝ) ≤ (1+η/4)*V.card := by
  intro T H r cap time
  obtain ⟨work,A,ok,_,ratio⟩ := shift_connected F O mc pub ht h inp pr he (shift_ok s)
    z (show 0 < η/4 by positivity) (by linarith) hp r
  let o := originFor F E (offset s) B M q
  let D (k) := O.correct (scale_boundary h (o k) z) (inp.scale (o k) z) (hp (o k)) (cuts (M*q) q)
  let R (k) := (A k).image (tokenAt (t:=T.pick F H k) E (offset s) H (D k) (D k).sample)
  refine ⟨work,R,fun k m => ⟨A k,ok k m,rfl⟩,?_,?_⟩
  · intro k m
    exact Finset.card_image_le.trans ((ok _ m).1.trans (Nat.le_add_left _ _))
  intro t ht'
  have ht0 := (frame_mem (frame_positive B M)).mp ht'
  let k := T.index (encode H t)
  have m : k ∈ T.live F H r := T.active_at F H r ht0
  have x := T.pick_spec F H (Finset.mem_filter.mp m).2
  have v := table_replay (t:=T.pick F H k) (M:=M) (s:=offset s) h pr x.1
    (frame_positive B M) z (D k) (D k).sample (D k).sample_mem (A k) (ok _ m).2.2.1
  have d := v.2 _ ht0 x.2
  rw [scene_eq P z H]
  refine ⟨d.1,d.2,?_⟩
  change ∀ V, _ → ((R k).card:ℝ) ≤ _
  rw [show (R k).card = (A k).card from v.1]
  exact (ratio _ ht0).2

end SmallCover.Draft.Scheme
