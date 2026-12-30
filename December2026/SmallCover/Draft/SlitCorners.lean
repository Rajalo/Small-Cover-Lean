import SmallCover.Draft.SlitBoundary

/-! A corner is a boundary point with no straight local model. Away
from old corners, all corners of the cut lie among four specified
points per channel. This bound includes coincident heights. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

def straight (P : Set Plane) (p : Plane) :=
  ∃ i : Bool, (∀ᶠ q in 𝓝 p, q ∈ P ↔ halfAxis i p.1 q.1) ∨
    (∀ᶠ q in 𝓝 p, q ∈ P ↔ halfAxis i p.2 q.2)
def turns (P : Set Plane) := {p | p ∈ frontier P ∧ ¬straight P p}
def chart (P : Set Plane) (p : Plane) :=
  ∃ (i j : Bool) (c : Corner), ∀ᶠ q in 𝓝 p,
    q ∈ P ↔ c.holds (halfAxis i p.1 q.1) (halfAxis j p.2 q.2)

variable {p : Plane} {P Q : Set Plane} {l r b t : ℝ}

theorem Near.shape (e : Near p P Q) (g : chart Q p) : chart P p := by
  obtain ⟨i,j,c,h⟩ := g
  exact ⟨i,j,c,(e.and h).mono fun _ w => w.1.trans w.2⟩

theorem Near.flat (e : Near p P Q) (g : straight Q p) : straight P p := by
  obtain ⟨i,h|h⟩ := g
  · exact ⟨i,.inl ((e.and h).mono fun _ w => w.1.trans w.2)⟩
  exact ⟨i,.inr ((e.and h).mono fun _ w => w.1.trans w.2)⟩

theorem single_axis {l r x : ℝ} (a : l < r) (h : x ∈ Icc l r) :
    ∃ d : Bool, ∀ᶠ z in 𝓝 x, z ∈ Icc l r ↔ x ∈ Ioo l r ∨ halfAxis d x z := by
  have q := axis_near (u:=x) (d:=decide (x=l)) a (fun e => decide_eq_true e)
    (fun e => decide_eq_false (e.symm ▸ a.ne'))
  exact ⟨_,q.mono fun _ m => m.trans (and_iff_right h)⟩

theorem side_chart (e : Near p P (plate l r b t)) (lr : l < r) (bt : b < t)
    (x : p.1 = l ∨ p.1 = r) (y : p.2 ∈ Icc b t) :
    chart P p ∧ (straight P p ∨ p.2 = b ∨ p.2 = t) := by
  have mx : p.1 ∈ Icc l r := by rcases x with h|h <;> rw [h] <;> simp [lr.le]
  have nx : p.1 ∉ Ioo l r := by rcases x with h|h <;> rw [h] <;> simp
  obtain ⟨i,u⟩ := single_axis lr mx
  obtain ⟨j,v⟩ := single_axis bt y
  have m : ∀ᶠ q in 𝓝 p, q ∈ P ↔ halfAxis i p.1 q.1 ∧
      (p.2 ∈ Ioo b t ∨ halfAxis j p.2 q.2) := by
    filter_upwards [e,(continuous_fst.tendsto p).eventually u,
      (continuous_snd.tendsto p).eventually v] with q eq a c
    rw [eq]
    exact and_congr (a.trans (or_iff_right nx)) c
  by_cases z : p.2 ∈ Ioo b t
  · have h : ∀ᶠ q in 𝓝 p, q ∈ P ↔ halfAxis i p.1 q.1 :=
      m.mono fun _ w => w.trans (and_iff_left (.inl z))
    exact ⟨⟨i,j,.vertical,h⟩,.inl ⟨i,.inl h⟩⟩
  refine ⟨⟨i,j,.convex,m.mono fun _ w => w.trans (and_congr_right fun _ => or_iff_right z)⟩,.inr ?_⟩
  by_contra! g
  exact z ⟨lt_of_le_of_ne y.1 g.1.symm,lt_of_le_of_ne y.2 g.2⟩

namespace Cycles
variable {n : ℕ} (D : Cycles n) (i : Fin n)

theorem on_bank (h : p ∈ D.X i) (z : p ∈ frontier D.Q) :
    chart D.Q p ∧ (straight D.Q p ∨ p.2 = D.b i ∨ p.2 = D.t i) := by
  obtain ⟨l,m,r⟩ := D.width i
  have near := D.local_cut i h
  rcases (D.banks i h).mp z with x|x
  · exact side_chart (near.tr (at_left (x.trans_lt m))) l (D.height i) (.inr x) h.2
  exact side_chart (near.tr (at_right (m.trans_eq x.symm))) r (D.height i) (.inl x) h.2

theorem cut_orthogonal : orthogonal D.Q := by
  intro p hp
  by_cases z : p ∈ ⋃ i, D.X i
  · obtain ⟨j,h⟩ := mem_iUnion.mp z
    exact (D.on_bank j h hp).1
  exact (D.away z).shape (D.orth _ ((D.away z).rim.mp hp))

def ends (w : Fin n × Bool × Bool) : Plane :=
  (if w.2.1 then D.l w.1 else D.r w.1, if w.2.2 then D.b w.1 else D.t w.1)

theorem corner_location : turns D.Q \ turns D.P ⊆ range D.ends := by
  rintro p ⟨⟨h,g⟩,bad⟩
  by_cases z : p ∈ ⋃ i, D.X i
  · obtain ⟨j,u⟩ := mem_iUnion.mp z
    rcases (D.banks j u).mp h with x|x <;>
      rcases (D.on_bank j u h).2.resolve_left g with y|y
    · exact ⟨(j,true,true),Prod.ext x.symm y.symm⟩
    · exact ⟨(j,true,false),Prod.ext x.symm y.symm⟩
    · exact ⟨(j,false,true),Prod.ext x.symm y.symm⟩
    exact ⟨(j,false,false),Prod.ext x.symm y.symm⟩
  exact False.elim (bad ⟨(D.away z).rim.mp h,fun f => g ((D.away z).flat f)⟩)

theorem four_per_hole :
    (turns D.Q \ turns D.P).Finite ∧ (turns D.Q \ turns D.P).ncard ≤ 4*n := by
  have f := finite_range D.ends
  refine ⟨f.subset D.corner_location, (ncard_le_ncard D.corner_location f).trans ?_⟩
  rw [← image_univ]
  apply (ncard_image_le (f:=D.ends) finite_univ).trans
  simp [ncard_univ,Nat.card_eq_fintype_card,Nat.mul_comm]

end Cycles

end SmallCover.Draft.Mesh.Surgery


