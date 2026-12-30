import SmallCover.Draft.IndependentCaps

/-! Cost of the independent triangulation construction. Each triangle has only three incidences, even at vertices of high degree. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
structure TwoSides where
  c : ℕ
  run : ∀ D p, Halves D p
  cost : ∀ D p, canSlice D p → let r := run D p
    (∀ u, (r.get u).n ≤ 2^c * D.n) ∧
      r.time ≤ 2^c * sortCost D.n ∧ r.space ≤ 2^c * D.n

namespace TwoSides
variable (F : TwoSides) {D : Surface} {p : Blade}
def factor (c : ℕ) := 2^c + 1024*(2^(c+4)*(c+4+2))

theorem tag_count (h : canSlice D p) : (F.run D p).slots ≤ 2^(F.c+4)*D.n := by
  let R := F.run D p
  have z (u : Bool) : (faceList (R.get u)).length ≤ 5*(2^F.c*D.n) :=
    (R.result h u).size.trans (Nat.mul_le_mul_left 5 ((F.cost D p h).1 u))
  apply (Nat.add_le_add (z false) (z true)).trans
  rw [pow_add]
  linarith only [Nat.zero_le (2^F.c*D.n)]

theorem tag_sort (h : canSlice D p) :
    sortCost (F.run D p).slots ≤ 2^(F.c+4)*(F.c+4+2)*sortCost D.n := by
  have m := F.tag_count h
  have a := lg_power (p:=1) le_rfl (c:=F.c+4) (b:=D.n) (by simpa using m)
  exact (Nat.mul_le_mul m a).trans (le_of_eq (by unfold sortCost; ring))

theorem price (h : canSlice D p) :
    let r := (F.run D p).cut
    let d := 2^(factor F.c)
    r.n ≤ d * D.n ∧ (∀ u, (r.get u).n ≤ d * D.n) ∧
      r.time ≤ d * sortCost D.n ∧ r.space ≤ d * D.n := by
  intro r d
  let R := F.run D p
  let a := 2^(F.c+4)*(F.c+4+2)
  have f : 2^F.c + 1024*a ≤ d := (Nat.lt_two_pow_self (n:=factor F.c)).le
  have g : 2^F.c ≤ d := (Nat.le_add_right _ _).trans f
  have v : R.slots ≤ a*D.n := (F.tag_count h).trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega)))
  have u : a ≤ d := (Nat.le_mul_of_pos_left a (by decide : 0 < 1024)).trans ((Nat.le_add_left _ _).trans f)
  obtain ⟨s,t,w⟩ := F.cost D p h
  refine ⟨?_,fun i => (s i).trans (Nat.mul_le_mul_right D.n g),?_,?_⟩
  · have l : R.matchSet.card ≤ (faceList (R.get false)).length :=
      (Finset.card_filter_le _ _).trans ((Finset.card_filter_le _ _).trans (List.toFinset_card_le _))
    exact l.trans ((Nat.le_add_right _ _).trans (v.trans (Nat.mul_le_mul_right D.n u)))
  · apply (Nat.add_le_add t (Nat.mul_le_mul_left 1024 (F.tag_sort h))).trans
    rw [← mul_assoc 1024,← add_mul]
    exact Nat.mul_le_mul_right _ f
  apply (Nat.add_le_add w (Nat.mul_le_mul_left 1024 v)).trans
  rw [← mul_assoc 1024,← add_mul]
  exact Nat.mul_le_mul_right _ f


def single : Single where
  c := factor F.c
  split D p := (F.run D p).cut
  output D p a b := (F.run D p).result ⟨a,b⟩
  price _ _ a b := F.price ⟨a,b⟩
end TwoSides

def postings (A : Finset Facet) : Finset (Facet × Space) :=
  A.biUnion fun f => (coordSet f).image (fun x => (f,x))
theorem posted {A : Finset Facet} {f : Facet} {x : Space} :
    (f,x) ∈ postings A ↔ f ∈ A ∧ x ∈ corners f := by
  simp [postings,coord_mem]
theorem shared_vertex {A : Finset Facet} {f g : Facet} (m : f ∈ A) :
    hop A f g ↔ ∃ x, (f,x) ∈ postings A ∧ (g,x) ∈ postings A := by
  simp only [posted,m,true_and,hop]
  constructor
  · rintro ⟨l,x,a,b⟩
    exact ⟨x,a,l,b⟩
  rintro ⟨x,a,l,b⟩
  exact ⟨l,x,a,b⟩
theorem incidence_count (A : Finset Facet) : (postings A).card ≤ A.card*3 := by
  apply Finset.card_biUnion_le.trans
  have e (f : Facet) : (coordSet f).card ≤ 3 := by
    unfold coordSet
    exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ Finset.card_le_two)
  apply (Finset.sum_le_sum (g:=fun _ => 3) (fun i _ => Finset.card_image_le.trans (e i))).trans
  simp

/-- A single halfspace clipping operation. There are no assumptions about
the choice of diagonals or the order of the vertices of cap triangles. -/
structure HalfClip where
  c : ℕ
  get : Surface → Blade → Bool → Surface
  time : Surface → Blade → Bool → ℕ
  spaceUsed : Surface → Blade → Bool → ℕ
  embedded : ∀ D p, canSlice D p → ∀ u, Embedded (get D p u)
  shape : ∀ D p, canSlice D p → ∀ u, (get D p u).material = D.material ∩ half p u
  cost : ∀ D p, canSlice D p → ∀ u, (get D p u).n ≤ 2^c * D.n ∧
    time D p u ≤ 2^c * sortCost D.n ∧ spaceUsed D p u ≤ 2^c * D.n

def HalfClip.both (F : HalfClip) : TwoSides where
  c := F.c+1
  run D p := ⟨F.get D p, F.time D p false + F.time D p true,
    F.spaceUsed D p false + F.spaceUsed D p true, F.embedded D p, F.shape D p⟩
  cost D p h := by
    have g (m : ℕ) : 2^F.c*m + 2^F.c*m = 2^(F.c+1)*m := by ring
    have a := F.cost D p h
    refine ⟨fun u => (a u).1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.le_succ _))),?_,?_⟩
    · exact (Nat.add_le_add (a false).2.1 (a true).2.1).trans_eq (g _)
    exact (Nat.add_le_add (a false).2.2 (a true).2.2).trans_eq (g _)
end SmallCover.Draft.Clip.Position
