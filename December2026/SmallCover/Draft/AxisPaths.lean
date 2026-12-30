import SmallCover.Draft.Atoms
import SmallCover.Draft.Glue

/-! A path through an open ball that changes one coordinate at a time
avoids all points on two or more grid hyperplanes. The dimension is
arbitrary and the open set need not have a polyhedral boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

def safe (d : ℕ) := {p : Pt d | ∀ i j, i ≠ j →
  (⌊p i⌋ : ℝ) < p i ∨ (⌊p j⌋ : ℝ) < p j}

theorem off_safe : off d ⊆ safe d := fun _ hx i _ _ => .inl (hx i)

theorem line_step (sub : ball x r ⊆ S) (hp : p ∈ ball x r) (hq : q ∈ ball x r)
    (ofp : p ∈ off d) (i : Fin d) (fix : ∀ j, j ≠ i → p j = q j) :
    q ∈ connectedComponentIn (S ∩ safe d) p := by
  let L := {z : Pt d | ∀ j, j ≠ i → z j = p j}
  have cv : Convex ℝ L := by
    intro u hu v hv a b _ _ h j ne
    change a * u j + b * v j = p j
    rw [hu j ne,hv j ne,← add_mul,h,one_mul]
  have h : IsPreconnected (ball x r ∩ L) := ((convex_ball _ _).inter cv).isPreconnected
  apply h.subset_connectedComponentIn ⟨hp,fun _ _ => rfl⟩ _ ⟨hq,fun j g => (fix j g).symm⟩
  rintro w ⟨hw,f⟩
  refine ⟨sub hw,?_⟩
  intro a b ab
  by_cases e : a = i
  · right
    rw [f b (by exact fun h => ab (e.trans h.symm))]
    exact ofp b
  · left
    rw [f a e]
    exact ofp a

theorem switch_axes (sub : ball x r ⊆ S) (hr : 0 < r)
    (hp : p ∈ ball x r) (ofp : p ∈ off d) (hq : q ∈ ball x r) (ofq : q ∈ off d)
    (A : Finset (Fin d)) (same : ∀ j, j ∉ A → p j = q j) :
    q ∈ connectedComponentIn (S ∩ safe d) p := by
  induction A using Finset.induction_on generalizing q with
  | empty =>
    have eq : p = q := funext fun j => same j (by simp)
    rw [← eq]
    exact mem_connectedComponentIn ⟨sub hp,off_safe ofp⟩
  | @insert i A _ ih =>
    let w : Pt d := fun j => if j = i then p j else q j
    have hw : w ∈ ball x r := by
      rw [mem_ball,dist_pi_lt_iff hr] at hp hq ⊢
      intro j
      dsimp [w]
      split
      · exact hp j
      · exact hq j
    have fw : w ∈ off d := by
      intro j
      dsimp [w]
      split
      · exact ofp j
      · exact ofq j
    have eq : ∀ j, j ∉ A → p j = w j := by
      intro j h
      by_cases e : j = i
      · simp [w,e]
      · simpa only [w,if_neg e] using same j (by simp [h,e])
    rw [connectedComponentIn_eq (ih hw fw eq)]
    exact line_step sub hw hq fw i (fun j e => by simp [w,e])

theorem nearby_axes (sub : ball x r ⊆ S) (hr : 0 < r)
    (hp : p ∈ ball x r) (ofp : p ∈ off d) (hq : q ∈ ball x r) (ofq : q ∈ off d) :
    q ∈ connectedComponentIn (S ∩ safe d) p :=
  switch_axes sub hr hp ofp hq ofq Finset.univ (by simp)

variable {I : Type*} [Fintype I] {A : I → Set (Pt d)} {i j : I}

theorem bypass_corner (op : IsOpen S) (inc : ∀ i, A i ⊆ S ∩ off d)
    (con : ∀ i, IsPreconnected (A i)) (dense : S ⊆ closure (⋃ i, A i))
    (contact : Glue.Adj S A i j) :
    ReflTransGen (Glue.Adj (S ∩ safe d) A) i j := by
  obtain ⟨w,hw,hi,hj⟩ := contact
  obtain ⟨ε,pos,sub⟩ := Metric.isOpen_iff.mp op _ hw
  obtain ⟨p,hp,u⟩ := mem_closure_iff.mp hi _ isOpen_ball (mem_ball_self pos)
  obtain ⟨q,hq,v⟩ := mem_closure_iff.mp hj _ isOpen_ball (mem_ball_self pos)
  have ih (l : I) : A l ⊆ S ∩ safe d := fun _ hl => ⟨(inc l hl).1,off_safe (inc l hl).2⟩
  exact (Glue.components _ _ ih con (inter_subset_left.trans dense)
    ⟨ih i u,subset_closure u⟩ ⟨ih j v,subset_closure v⟩).mp
      (nearby_axes sub pos hp (inc i u).2 hq (inc j v).2)

end SmallCover.Draft.Grid
