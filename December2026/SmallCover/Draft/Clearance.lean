import SmallCover.Draft.TubeBudgets
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-! Uniform clearance for finitely many straight edges. The safe radius is a single positive rational even when the permitted contact sets depend on the edge pair. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Metric Set
theorem isCompact_segment (x y : Space) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem uniform_cut {I : Type} [Fintype I] (g : I → ℝ) (hg : ∀ i, 0 < g i)
    {a : ℝ} (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ ∀ i, b ≤ g i := by
  suffices ∀ S : Finset I, ∃ b : ℝ, 0 < b ∧ b ≤ a ∧ ∀ i ∈ S, b ≤ g i by
    obtain ⟨b,hb,e,hs⟩ := this Finset.univ
    exact ⟨b,hb,e,fun i => hs i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨a,ha,le_rfl,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨b,hb,e,hs⟩ := ih
    refine ⟨min b (g i),lt_min hb (hg i),(min_le_left _ _).trans e,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h
    · exact min_le_right _ _
    exact (min_le_left _ _).trans (hs j h)

theorem clearance {S T : Set Space} (cs : IsCompact S) (ct : IsClosed T)
    (U : Set Space) (op : IsOpen U) (ok : S ∩ T ⊆ U) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t < δ, ∀ x ∈ cthickening t S ∩ cthickening t T,
      ∃ y ∈ U, dist x y < r := by
  have dis : Disjoint (S \ U) T := disjoint_left.mpr fun _ hy ht =>
    hy.2 (ok ⟨hy.1,ht⟩)
  obtain ⟨a,ha,sep⟩ := dis.exists_cthickenings (cs.diff op) ct
  refine ⟨min a r,lt_min ha hr,?_⟩
  intro t ht x hx
  obtain ⟨y,hy,dy⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' (lt_min ha hr) ht S hx.1)
  refine ⟨y,?_,(lt_min_iff.mp dy).2⟩
  by_contra hn
  exact disjoint_left.mp sep
    (mem_cthickening_of_dist_le x y a (S \ U) ⟨hy,hn⟩ (lt_min_iff.mp dy).1.le)
    (cthickening_mono (lt_min_iff.mp ht).1.le T hx.2)

variable {E V : Type} {H : E → Class → V} {A : Finset Class}
def onWire (H : E → Class → V) (w : Wire E A) (u : Node E V) :=
  u = (endpoints H w).1 ∨ u = (endpoints H w).2
def axis (H : E → Class → V) (p : Node E V → Space) (w : Wire E A) :=
  segment ℝ (p (endpoints H w).1) (p (endpoints H w).2)

structure Embedded (H : E → Class → V) (A : Finset Class) (ε : ℝ)
    (p : Node E V → Space) : Prop where
  perturb : ∀ u, near (ε/100) (p u) (nominal ε u)
  cross : ∀ w z : Wire E A, w ≠ z → ∀ x ∈ axis H p w ∩ axis H p z,
    ∃ v, onWire H w v ∧ onWire H z v ∧ x = p v
  tip : ∀ e, ∀ w : Wire E A, w ≠ .inl e → p (.tip e) ∉ axis H p w

variable {ε : ℝ} {p : Node E V → Space}
theorem dist_near {x y : Space} {r : ℝ} (h : dist x y ≤ r) : near r x y :=
  fun j => by rw [← Real.dist_eq]; exact (dist_le_pi_dist x y j).trans h

theorem joint_clearance (em : Embedded H A ε p) (hp : 0 < ε) (i j : Wire E A) :
    ∃ a : ℝ, 0 < a ∧ ∀ t < a, i ≠ j →
      ∀ x ∈ cthickening t (axis H p i) ∩ cthickening t (axis H p j),
        ∃ v, onWire H i v ∧ onWire H j v ∧ near (ε/100) x (p v) := by
  by_cases eq : i = j
  · exact ⟨1,one_pos,fun _ _ ne => (ne eq).elim⟩
  let D := {v | onWire H i v ∧ onWire H j v}
  let U := ⋃ v ∈ D, ball (p v) (ε/200)
  have op : IsOpen U := isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_ball
  have sub : axis H p i ∩ axis H p j ⊆ U := by
    intro x hx
    obtain ⟨v,h,g,rfl⟩ := em.cross i j eq x hx
    exact mem_iUnion₂.mpr ⟨v,⟨h,g⟩,mem_ball_self (by positivity)⟩
  obtain ⟨a,ha,ca⟩ := clearance (isCompact_segment _ _) (isCompact_segment _ _).isClosed
    U op sub (by positivity : 0 < ε/200)
  refine ⟨a,ha,?_⟩
  intro t ht _ x hx
  obtain ⟨y,hy,dy⟩ := ca t ht x hx
  obtain ⟨v,hv,g⟩ := mem_iUnion₂.mp hy
  exact ⟨v,hv.1,hv.2,dist_near (by linarith [dist_triangle x y (p v),mem_ball.mp g])⟩

theorem tip_clearance (em : Embedded H A ε p) (e : E) (i : Wire E A) :
    ∃ a : ℝ, 0 < a ∧ ∀ t < a, i ≠ .inl e → p (.tip e) ∉ cthickening t (axis H p i) := by
  by_cases h : i = .inl e
  · exact ⟨1,one_pos,fun _ _ ne => (ne h).elim⟩
  have d : Disjoint (axis H p i) {p (.tip e)} := disjoint_singleton_right.mpr (em.tip e i h)
  obtain ⟨a,ha,g⟩ := d.exists_cthickenings (isCompact_segment _ _) isClosed_singleton
  refine ⟨a,ha,?_⟩
  intro t ht _ x
  exact disjoint_left.mp g (cthickening_mono ht.le _ x)
    (mem_cthickening_of_dist_le _ _ _ _ (mem_singleton _) (by simpa using ha.le))

end SmallCover.Draft.Stars
