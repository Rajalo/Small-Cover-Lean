import SmallCover.Draft.AvoidSkeleton

/-! Interior stars are connected through incident triangular walls. The only incidence rule is local, away from the one-dimensional skeleton. No routing or connectivity certificate is supplied. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Complex3
set_option maxHeartbeats 2200000

open Set Grid Events Relation
variable {I : Type} {T : Complex3 I}

def around (T : Complex3 I) (x : Space) :=
  ⋂ f, if x ∈ faceSet (T.tri f) then univ else (faceSet (T.tri f))ᶜ

theorem around_open (T : Complex3 I) (x : Space) : IsOpen (T.around x) := by
  apply isOpen_iInter_of_finite
  intro f
  split
  · exact isOpen_univ
  exact ((Ray.face_closed _).preimage charts.continuous).isOpen_compl

theorem around_mem (T : Complex3 I) (x : Space) : x ∈ T.around x :=
  mem_iInter.mpr fun f => by split <;> simp_all

theorem transfer_step {x y : Space} (m : y ∈ T.around x) {a b} (h : T.stepAt y a b) :
    T.stepAt x a b := by
  obtain ⟨f,g,e⟩ := h
  refine ⟨f,?_,e⟩
  by_contra neg
  have r := mem_iInter.mp m f
  rw [if_neg neg] at r
  exact r g

def portion (T : Complex3 I) (p : Fin T.tets → Prop) :=
  ⋃ i ∈ Finset.univ.filter p, closure (T.region i)
theorem portion_iff (p : Fin T.tets → Prop) {y} :
    y ∈ T.portion p ↔ ∃ i, p i ∧ y ∈ closure (T.region i) := by
  simp [portion]
theorem portion_closed (T : Complex3 I) (p : Fin T.tets → Prop) : IsClosed (T.portion p) :=
  isClosed_biUnion_finset fun _ _ => isClosed_closure

variable {J : Type} [Fintype J]
theorem star_of_faces (openWindow : IsOpen T.window)
    (op : ∀ i, IsOpen (T.region i)) (dense : T.window ⊆ closure (⋃ i, T.region i))
    (e : J → Rod)
    (meet : ∀ y ∈ T.window, free e y → ∀ i j, i ≠ j →
      y ∈ closure (T.region i) → y ∈ closure (T.region j) → T.stepAt y i j)
    (x : Space) (hx : x ∈ T.window) (a b : Fin T.tets)
    (ha : x ∈ closure (T.region a)) (hb : x ∈ closure (T.region b)) :
    ReflTransGen (T.stepAt x) a b := by
  obtain ⟨r,positive,sub⟩ := Metric.isOpen_iff.mp (openWindow.inter (around_open T x))
    x ⟨hx,around_mem T x⟩
  let U := Metric.ball x r
  have get (i) (hi : x ∈ closure (T.region i)) : ∃ z ∈ U ∩ T.region i, free e z :=
    find_free e (Metric.isOpen_ball.inter (op i))
      (mem_closure_iff.mp hi U Metric.isOpen_ball (Metric.mem_ball_self positive))
  obtain ⟨u,⟨hu,mu⟩,gu⟩ := get a ha
  obtain ⟨v,⟨hv,mv⟩,gv⟩ := get b hb
  obtain ⟨S,conn,su,sv,sm,good⟩ := detour Metric.isOpen_ball (convex_ball x r) hu hv gu gv
  let p := ReflTransGen (T.stepAt x) a
  let q := fun i => ¬ p i
  by_contra neg
  have cover : S ⊆ T.portion p ∪ T.portion q := by
    intro z hz
    have g := dense (sub (sm hz)).1
    rw [closure_iUnion_of_finite] at g
    obtain ⟨i,h⟩ := mem_iUnion.mp g
    by_cases w : p i
    · exact Or.inl ((portion_iff p).mpr ⟨i,w,h⟩)
    exact Or.inr ((portion_iff q).mpr ⟨i,w,h⟩)
  obtain ⟨z,sz,leftSide,rightSide⟩ := isPreconnected_closed_iff.mp conn _ _
    (T.portion_closed p) (T.portion_closed q) cover
    ⟨u,su,(portion_iff p).mpr ⟨a,ReflTransGen.refl,subset_closure mu⟩⟩
    ⟨v,sv,(portion_iff q).mpr ⟨b,neg,subset_closure mv⟩⟩
  obtain ⟨i,pi,zi⟩ := (portion_iff p).mp leftSide
  obtain ⟨j,qj,zj⟩ := (portion_iff q).mp rightSide
  have inU := sub (sm sz)
  have step := meet z inU.1 (good z sz) i j (fun eq => qj (eq ▸ pi)) zi zj
  exact qj (ReflTransGen.tail pi (transfer_step inU.2 step))

end SmallCover.Draft.Stars.Complex3
