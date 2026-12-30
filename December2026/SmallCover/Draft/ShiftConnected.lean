import SmallCover.Draft.ShiftPricing
import SmallCover.Draft.MaskTags

/-! Compress the connected routine, with a local trace on every live face. Indexing the table by arbitrary words is only a specification. Only the finite live set is materialized. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Density Lattice Template DistrictData
variable {n B q M : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane}
  {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}

def resultAt (mc : ModelChecking) (b u M q : ℕ) (Q : Set XY)
    (S : Finset (District Q M q)) (γ : ℝ) :=
  S.card ≤ u*(M*q+q)^2 ∧
  (∃ (_inst : Fintype (District Q M q)) (w : ℕ),
    efficient mc (rows Q (district (M*q)) q) ((q+1)^2) b (u*(M*q+q)^2) u S w ∧
    w ≤ connectedBudget mc M q b u) ∧ physicalCover Q M q S ∧
    ∀ U, physicalCover Q M q U → (S.card:ℝ) ≤ (1+γ)*U.card

theorem from_search (O : LineOverlay Polygon) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler) (h : Boundary E P) (inp : Presented E P)
    (he : EdgeHeight E B) (hq : 0 < q) (pos : 0 < γ) (le : γ ≤ 1)
    (a : Origin) (hb : originBits a B) (hp : Polygon (tileXY a q P)) (M : ℕ) :
    ∃ S, resultAt mc ⌈c/γ^2⌉₊ (overlayBound O n (localBits B q) (M*q) q)
      M q (tileXY a q P) S γ := by
  let Q := tileXY a q P
  have g := scale_boundary h a hq
  have z := read_cost O g hp (scale_height he hb q) (M*q) q
  let G : (DistrictData.read (O.build (localList a q E) (cuts (M*q) q)).val.2 (M*q) q).Geometry Q (M*q) q := fromDiagram (O.correct g (inp.scale a hq) hp (cuts (M*q) q))
  letI : Fintype (District Q M q) := (family_finite G.cells q (district (M*q))).fintype
  obtain ⟨_,_,_,S,w,trace,cost,cov,approx⟩ :=
    connected_search (M:=M) (q:=q) mc pub ht G hp (regular_xy g) pos le z.2
  have j := (database_encoding G).2.2.2.1
  refine ⟨S,?_,⟨inferInstance,w,trace,(Nat.le_add_left w _).trans cost⟩,cov,approx⟩
  rw [Nat.mul_comm _ ((M*q+q)^2)]
  exact (Finset.card_le_univ S).trans (j.trans (Nat.mul_le_mul_left _ z.2))

theorem shift_connected (F : Counter) (O : LineOverlay Polygon) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (inp : Presented E P) (pr : proper E) (he : EdgeHeight E B)
    (hs : isShift s M) (hq : 0 < q) (pos : 0 < γ) (le : γ ≤ 1)
    (hp : ∀ a : Origin, Polygon (tileXY a q P)) (r : Seed n M q) :
    let T := shiftModel E s B M q
    let H := frame B M
    let w := placeWidth B M
    let u := overlayBound O n (localBits w q) (M*q) q
    let b := ⌈c/γ^2⌉₊
    let K' := u+(M*q+q)^2+u*(M*q+q)^2
    let budget := connectedTime O mc n w M q b
    let Q := fun k => tileXY (originFor F E s B M q k) q P
    T.charge F H (B+M+2) (eventWidth B M q) K' r (fun _ => budget) ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) K' budget ∧
    ∃ R : ∀ k, Finset (District (Q k) M q),
      (∀ k ∈ T.live F H r, resultAt mc b u M q (Q k) (R k) γ) ∧
      (∑ k ∈ T.live F H r, T.multiplicity F H k * (R k).card) =
        (∑ t ∈ origins H, (R (T.index t)).card) ∧
      ∀ t ∈ origins H, let Y := tileXY (shiftAt s M t) q P
        (∃ S, physicalCover Y M q S ∧ S.card ≤ (R (T.index t)).card) ∧
        ∀ V, physicalCover Y M q V → ((R (T.index t)).card:ℝ) ≤ (1+γ)*V.card := by
  intro T H w u b K' budget Q
  refine ⟨(shift_budget F he hs r K' budget (fun _ => budget) (fun _ _ => le_rfl)).2,?_⟩
  have hh : EdgeHeight E w := fun i v j => (he i v j).mono (by unfold w placeWidth; omega)
  have g (k) : ∃ S, k ∈ T.live F H r → resultAt mc b u M q (Q k) S γ := by
    by_cases m : k ∈ T.live F H r
    · have z := T.pick_spec F H (Finset.mem_filter.mp m).2
      obtain ⟨S,j⟩ := from_search O mc pub ht h inp hh hq pos le _ (placed_bits hs z.1) (hp _) M
      exact ⟨S,fun _ => j⟩
    exact ⟨∅,fun e => (m e).elim⟩
  choose R ok using g
  refine ⟨R,ok,T.price_live F H r (fun k => (R k).card),?_⟩
  intro t ht'
  have m := T.active_at F H r ht'
  have z := T.pick_spec F H (Finset.mem_filter.mp m).2
  obtain ⟨_,_,cov,ratio⟩ := ok _ m
  exact ratio_reuse h pr z.1 ht' (frame_positive B M) hq z.2 _ (by positivity) cov ratio

end SmallCover.Draft.Reuse
