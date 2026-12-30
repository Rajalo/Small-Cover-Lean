import SmallCover.Draft.RimWalk
import SmallCover.Draft.RimCorners

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {C : ℤ} (A : Grid F C) (x y : Point F C)

theorem lattice_inj : Function.Injective realPt := by
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [realPt]

theorem shared (hx : p ∈ edge A x) (hy : p ∈ edge A y) :
    x = y ∨ (cycles A x = y ∧ p = realPt y) ∨ (cycles A y = x ∧ p = realPt x) := by
  by_cases e : x = y
  · exact .inl e
  have n : x.val ≠ y.val := fun h => e (Subtype.ext h)
  have ax : arc (filled F) x (cycles A x) := go A x
  have ay : arc (filled F) y (cycles A y) := go A y
  rcases meeting ax ay n hx hy with ⟨a|a,b|b⟩
  · exact (n (lattice_inj (a.symm.trans b))).elim
  · exact .inr (.inr ⟨Subtype.ext (lattice_inj (b.symm.trans a)),a⟩)
  · exact .inr (.inl ⟨Subtype.ext (lattice_inj (a.symm.trans b)),b⟩)
  · exact (e ((cycles A).injective (Subtype.ext (lattice_inj (a.symm.trans b))))).elim

theorem touch (hx : p ∈ edge A x) (hy : p ∈ edge A y) : (cycles A).SameCycle x y := by
  rcases shared A x y hx hy with rfl|⟨e,_⟩|⟨e,_⟩
  · exact .rfl
  · rw [← e,Equiv.Perm.sameCycle_apply_right]
  · rw [← e,Equiv.Perm.sameCycle_apply_left]

def lines (S : Set (Point F C)) := ⋃ i ∈ S, edge A i

theorem closed_lines (S : Set (Point F C)) : IsClosed (lines A S) :=
  (Set.toFinite S).isClosed_biUnion (fun _ _ => isClosed_Icc.prod isClosed_Icc)

/-- A connected frontier is one simple cycle, with all its collinear
subdivision vertices included. -/
theorem single (h : IsPreconnected (frontier (region F))) : (cycles A).SameCycle x y := by
  let S := {v | (cycles A).SameCycle x v}
  by_contra bad
  have cov : frontier (region F) ⊆ lines A S ∪ lines A Sᶜ := by
    rw [read_grid A]
    intro z hz
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    by_cases b : v ∈ S
    · exact .inl (mem_iUnion₂.mpr ⟨v,b,hv⟩)
    exact .inr (mem_iUnion₂.mpr ⟨v,b,hv⟩)
  have hit (v : Point F C) (T : Set (Point F C)) (m : v ∈ T) :
      (frontier (region F) ∩ lines A T).Nonempty := by
    have a : realPt v ∈ edge A v := side_left ..
    rw [read_grid A]
    exact ⟨_,mem_iUnion.mpr ⟨_,a⟩,mem_iUnion₂.mpr ⟨v,m,a⟩⟩
  obtain ⟨z,_,u,v⟩ := isPreconnected_closed_iff.mp h _ _ (closed_lines A S)
    (closed_lines A Sᶜ) cov (hit x S (Equiv.Perm.SameCycle.rfl)) (hit y Sᶜ bad)
  obtain ⟨a,ha,m⟩ := mem_iUnion₂.mp u
  obtain ⟨b,hb,n⟩ := mem_iUnion₂.mp v
  exact hb (Equiv.Perm.SameCycle.trans ha (touch A a b m n))

theorem full_walk (h : IsPreconnected (frontier (region F))) : y ∈ walk A x :=
  (in_walk A x y).mpr (single A x y h)

theorem not_short : 3 ≤ (walk A x).length := by
  obtain ⟨h,_,e⟩ := closed_walk A x
  by_contra! a
  have u : arc (filled F) x (cycles A x) := go A x
  have v : arc (filled F) (cycles A x) (cycles A (cycles A x)) := go A _
  rcases (show (walk A x).length = 1 ∨ (walk A x).length = 2 by omega) with b|b
  · rw [b,Function.iterate_one] at e
    exact apart u (congrArg Subtype.val e.symm)
  · rw [b] at e
    change cycles A (cycles A x) = x at e
    rw [e] at v
    exact irreversible u v

theorem corners (h : IsConnected (frontier (region F))) : (leaders A).card = 1 := by
  obtain ⟨p,hp⟩ := h.nonempty
  rw [read_grid A] at hp
  obtain ⟨t,_⟩ := mem_iUnion.mp hp
  obtain ⟨v,⟨hv,_⟩,e⟩ := leader A t
  apply Finset.card_eq_one.mpr
  refine ⟨v,?_⟩
  ext z
  rw [Finset.mem_singleton]
  exact ⟨fun m => e _ ⟨m,full_walk A z t h.isPreconnected⟩,fun m => m.symm ▸ hv⟩

end SmallCover.Draft.Mesh.Rim
