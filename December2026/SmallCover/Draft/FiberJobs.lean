import SmallCover.Draft.GeometricStar

/-! Connected job construction by propagation in an open box. Every included closed tube is contained in the closure of one open component. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} {H : E → Class → V} {A : Finset Class} {ε : ℝ}
variable (R : Realization H A ε) (o : Space) (u : Node E V)
def Realization.fiber (R : Realization H A ε) (o : Space) (u : Node E V) :=
  connectedComponentIn (interior R.solid ∩ interior (Cube o 1)) (R.pos u)
def Realization.job (R : Realization H A ε) (o : Space) (u : Node E V) :=
  closure (R.fiber o u)

theorem fiber_job (h : R.pos u ∈ R.fiber o u) : Good R.solid 1 (R.job o u) := by
  have hs := connectedComponentIn_subset (interior R.solid ∩ interior (Cube o 1)) (R.pos u)
  exact ⟨o,R.fiber o u,(isOpen_interior.inter isOpen_interior).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (hs h),hs.trans inter_subset_left,
    hs.trans (inter_subset_right.trans interior_subset),rfl⟩

theorem seed {w : Wire E A} (h : R.body w ⊆ Cube o 1)
    (hu : u = (endpoints H w).1 ∨ u = (endpoints H w).2) :
    R.pos u ∈ R.fiber o u :=
  mem_connectedComponentIn ⟨interior_mono (subset_iUnion R.body w) (R.attach w u hu),
    interior_mono h (R.attach w u hu)⟩

theorem extend {w : Wire E A} (h : R.body w ⊆ Cube o 1) {a b : Node E V}
    (ha : a = (endpoints H w).1 ∨ a = (endpoints H w).2)
    (hb : b = (endpoints H w).1 ∨ b = (endpoints H w).2)
    (inside : R.pos a ∈ R.fiber o u) :
    R.pos b ∈ R.fiber o u ∧ R.body w ⊆ R.job o u := by
  have hs : interior (R.body w) ⊆ R.fiber o u := by
    unfold Realization.fiber
    rw [connectedComponentIn_eq inside]
    exact (R.connected w).isPreconnected.subset_connectedComponentIn (R.attach w a ha)
      (subset_inter (interior_mono (subset_iUnion R.body w)) (interior_mono h))
  exact ⟨hs (R.attach _ b hb),(R.regular w).symm.subset.trans (closure_mono hs)⟩

theorem take_stage (e : E) (c : ↥A) (d : Fin 3)
    (h : ∀ l : Fin 4, l ≠ 3 → R.body (.inr (e,c,d,l)) ⊆ Cube o 1)
    (inside : R.pos (milestone H e c (3*d.val+3)) ∈ R.fiber o u ∨
      R.pos (milestone H e c (3*d.val+2)) ∈ R.fiber o u) :
    R.pos (milestone H e c (3*d.val)) ∈ R.fiber o u ∧
      ∀ l : Fin 4, l ≠ 3 → R.body (.inr (e,c,d,l)) ⊆ R.job o u := by
  let p (i : ℕ) := milestone H e c (3*d.val+i)
  have mid : R.pos (p 2) ∈ R.fiber o u ∧ R.body (.inr (e,c,d,2)) ⊆ R.job o u := by
    rcases inside with g|g
    · exact extend R o u (h 2 (by decide)) (a:=p 3) (b:=p 2) (.inr rfl) (.inl rfl) g
    · exact ⟨g,(extend R o u (h 2 (by decide)) (a:=p 2) (b:=p 3) (.inl rfl) (.inr rfl) g).2⟩
  have t := extend R o u (h 1 (by decide)) (a:=p 2) (b:=p 1) (.inr rfl) (.inl rfl) mid.1
  have l := extend R o u (h 0 (by decide)) (a:=p 1) (b:=p 0) (.inr rfl) (.inl rfl) t.1
  refine ⟨l.1,?_⟩
  intro j ne
  fin_cases j
  · exact l.2
  · exact t.2
  · exact mid.2
  · exact (ne rfl).elim

end SmallCover.Draft.Stars
