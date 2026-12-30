import SmallCover.Draft.TokenReplay

/-! A single finite table of placement numbers and ternary sign strings suffices. Attach those actual records to the local outputs and price the same table, counting repeated jobs. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Density Lattice Template DistrictData
variable {n B q M : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane}
  {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}

def entriesCost (j k : ℕ) := (j+1)*(k+1)
theorem stored_bound {α β : Type} (l : Finset α) (f : α → Finset β)
    {j k m} (a : l.card ≤ m) (g : ∀ i ∈ l, (f i).card ≤ k) :
    (∑ i ∈ l, entriesCost j (f i).card) ≤ m * entriesCost j k := by
  have b (i) (hi : i ∈ l) : entriesCost j (f i).card ≤ entriesCost j k :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (g i hi))
  apply (Finset.sum_le_sum b).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ a

theorem solution_table (F : Counter) (O : LineOverlay Polygon) (mc : ModelChecking)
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
          ((saved (T.index t)).card:ℝ) ≤ (1+γ)*V.card := by
  intro T H w u b K' budget Q L j
  obtain ⟨z,R,ok,_,a⟩ := shift_connected F O mc pub ht h inp pr he hs hq pos le hp r
  let o := originFor F E s B M q
  let D (k) := O.correct (scale_boundary h (o k) hq) (inp.scale (o k) hq) (hp (o k)) (cuts (M*q) q)
  let saved (k) := (R k).image (tokenAt (t:=T.pick F H k) E s H (D k) (D k).sample)
  have row (k) (hk : k ∈ L) : (saved k).card = (R k).card ∧
      ∀ t ∈ origins H, k = T.index t → delivers E s P M q H t (saved k) := by
    have x := T.pick_spec F H (Finset.mem_filter.mp hk).2
    have v := table_replay (t:=T.pick F H k) (M:=M) (s:=s) h pr x.1
      (frame_positive B M) hq (D k) (D k).sample (D k).sample_mem (R k) (ok _ hk).2.2.1
    exact ⟨v.1,fun t m e => v.2 t m (x.2.trans e)⟩
  have ks : L.card ≤ keyCap j := by
    simpa only [j,linesSize,keyCap,events,lines_count] using T.live_bound F H r
  refine ⟨z,R,saved,fun k m => ⟨ok k m,(row k m).1⟩,stored_bound _ _ ks ?_,
    T.price_live F H r (fun k => (saved k).card),?_⟩
  · intro k g
    rw [(row k g).1]
    exact (ok k g).1
  intro t m
  have live := T.active_at F H r m
  have w := row _ live
  refine ⟨live,w.2 t m rfl,?_⟩
  rw [w.1]
  exact (a t m).2

end SmallCover.Draft.Reuse
