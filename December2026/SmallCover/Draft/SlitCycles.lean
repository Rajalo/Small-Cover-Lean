import SmallCover.Draft.SlitInput

/-! Input convention for a polygon with n holes in mesh coordinates.
The outer boundary and the n inner boundaries are supplied separately.
For each inner boundary, a top edge is marked and split after its first
mesh unit. The rest of that cycle is a connected arc between the two
endpoints, disjoint from the open unit segment. The bar over this unit
segment identifies the column in the vertical subdivision. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {n : ℕ}

structure Cycles (n : ℕ) where
  F : Set Bar
  subd : Vertical F
  orth : orthogonal (unionOf F)
  C : Option (Fin n) → Set Plane
  surface : frontier (unionOf F) = ⋃ k, C k
  outer : IsConnected (C none)
  separate : ∀ j k, j ≠ k → Disjoint (C j) (C k)
  bar : Fin n → Bar
  present : ∀ i, bar i ∈ F
  maximum : ∀ i, ∀ p ∈ C (some i), p.2 ≤ ((bar i).bot:ℝ)
  rest : Fin n → Set Plane
  arc : ∀ i, IsConnected (rest i)
  west : ∀ i, (((bar i).col:ℝ),((bar i).bot:ℝ)) ∈ rest i
  east : ∀ i, (((bar i).col:ℝ)+1,((bar i).bot:ℝ)) ∈ rest i
  clear : ∀ i, ∀ x : ℝ, ((bar i).col:ℝ) < x → x < ((bar i).col:ℝ)+1 →
    (x,((bar i).bot:ℝ)) ∉ rest i
  whole : ∀ i, C (some i) = rest i ∪
    horiz ((bar i).col:ℝ) (((bar i).col:ℝ)+1) ((bar i).bot:ℝ)

namespace Cycles
variable (D : Cycles n) (i : Fin n)

def P := unionOf D.F
def a (i : Fin n) := (D.bar i).col
def b (i : Fin n) : ℝ := (D.bar i).bot
def t (i : Fin n) : ℝ := (D.bar i).top
def l (i : Fin n) := (D.a i:ℝ) + lo i
def r (i : Fin n) := (D.a i:ℝ) + hi i
def X := channel D.a D.b D.t
def Q := cut D.P (slits D.a D.b D.t)

def piece (i : Fin n) := D.rest i ∪ horiz (D.a i) (D.l i) (D.b i) ∪
  horiz (D.r i) ((D.a i:ℝ)+1) (D.b i)
def R : Option (Fin n) → Set Plane
  | none => D.C none
  | some j => D.piece j

theorem width : (D.a i:ℝ) < D.l i ∧ D.l i < D.r i ∧ D.r i < (D.a i:ℝ)+1 := by
  obtain ⟨u,v,w⟩ := quarter i
  unfold l r
  exact ⟨by linarith,by linarith,by linarith⟩

theorem height : D.b i < D.t i := Int.cast_lt.mpr (D.subd.pos _ (D.present i))

theorem rect : D.X i = plate (D.l i) (D.r i) (D.b i) (D.t i) := rfl

theorem gap (j : Fin n) (ne : i ≠ j) : Disjoint (D.X i) (D.X j) :=
  disjoint_slits _ _ _ ne

theorem channel_bar {p : Plane} (z : p ∈ D.X i) : inBar (D.bar i) p :=
  ⟨⟨(D.width i).1.trans_le z.1.1,z.1.2.trans_lt (D.width i).2.2⟩,z.2⟩

theorem bottom {x : ℝ} (h : x ∈ Icc (D.l i) (D.r i)) :
    (x,D.b i) ∈ D.C (some i) := by
  rw [D.whole]
  exact .inr ⟨⟨(D.width i).1.le.trans h.1,h.2.trans (D.width i).2.2.le⟩,rfl⟩

theorem first {x : ℝ} (h : x ∈ Icc (D.l i) (D.r i)) :
    IsLeast {y | D.b i < y ∧ (x,y) ∈ frontier D.P} (D.t i) :=
  first_hit D.subd (D.present i) ((D.width i).1.trans_le h.1) (h.2.trans_lt (D.width i).2.2)

theorem arcs (j : Option (Fin n)) : IsConnected (D.R j) := by
  cases j with
  | none => exact D.outer
  | some i =>
    have h := D.width i
    have x := (D.arc i).union (t:=horiz (D.a i) (D.l i) (D.b i))
      ⟨_,D.west i,⟨le_rfl,h.1.le⟩,rfl⟩ (horiz_conn h.1.le _)
    exact x.union ⟨_,.inl (D.east i),⟨h.2.2.le,le_rfl⟩,rfl⟩ (horiz_conn h.2.2.le _)

theorem old (j : Option (Fin n)) : D.R j ⊆ D.C j := by
  cases j with
  | none => exact Subset.rfl
  | some i =>
    rw [D.whole]
    have h := D.width i
    rintro p ((w|w)|w)
    · exact .inl w
    · exact .inr ⟨⟨w.1.1,w.1.2.trans (h.2.1.trans h.2.2).le⟩,w.2⟩
    exact .inr ⟨⟨(h.1.trans h.2.1).le.trans w.1.1,w.1.2⟩,w.2⟩

theorem torn : D.C (some i) ⊆ D.R (some i) ∪ D.X i := by
  rw [D.whole]
  rintro p (h|⟨⟨hl,hr⟩,y⟩)
  · exact .inl (.inl (.inl h))
  rcases le_total p.1 (D.l i) with a|a
  · exact .inl (.inl (.inr ⟨⟨hl,a⟩,y⟩))
  rcases le_total (D.r i) p.1 with b|b
  · exact .inl (.inr ⟨⟨b,hr⟩,y⟩)
  change p.2 = D.b i at y
  exact .inr ⟨⟨a,b⟩,y.ge,y.le.trans (D.height i).le⟩

theorem ports : (D.l i,D.b i) ∈ D.R (some i) ∧ (D.r i,D.b i) ∈ D.R (some i) :=
  ⟨.inl (.inr ⟨⟨(D.width i).1.le,le_rfl⟩,rfl⟩),
    .inr ⟨⟨le_rfl,(D.width i).2.2.le⟩,rfl⟩⟩

theorem top_link : ∃ j, (D.X i ∩ D.R j).Nonempty ∧ ∀ k, j = some k → D.b i < D.b k := by
  let p : Plane := (D.l i,D.t i)
  have h := (D.first i ⟨le_rfl,(D.width i).2.1.le⟩).1.2
  change p ∈ frontier (unionOf D.F) at h
  rw [D.surface] at h
  obtain ⟨j,hj⟩ := mem_iUnion.mp h
  have x : p ∈ D.X i := ⟨⟨le_rfl,(D.width i).2.1.le⟩,(D.height i).le,le_rfl⟩
  have rise : ∀ k, j = some k → D.b i < D.b k := by
    rintro k rfl
    exact (D.height i).trans_le (D.maximum k p hj)
  refine ⟨j,⟨p,x,?_⟩,rise⟩
  cases j with
  | none => exact hj
  | some k =>
    have ne : i ≠ k := fun e => (rise k rfl).ne (congrArg D.b e)
    exact (D.torn k hj).resolve_right (fun h => disjoint_left.mp (D.gap i k ne) x h)

end Cycles

end SmallCover.Draft.Mesh.Surgery
