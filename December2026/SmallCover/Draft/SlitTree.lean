import SmallCover.Draft.SimpleDomain

/-! Cutting between cycles. Each R is an old cycle without its own
bottom opening. The closed rectangles X have two sides surviving on Q.
Only rectangles starting strictly lower can tear a given R elsewhere.
The statements here do not prescribe an order of performing cuts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {n : ℕ} {Q : Set Plane} {X : Fin n → Set Plane}
    {R : Option (Fin n) → Set Plane} {b : Fin n → ℝ}

def filled (R : Option (Fin n) → Set Plane) (X : Fin n → Set Plane) :=
  (⋃ j, R j) ∪ ⋃ i, X i

structure Cuts (R : Option (Fin n) → Set Plane) (X : Fin n → Set Plane)
    (b : Fin n → ℝ) (Q : Set Plane) : Prop where
  closed : IsClosed Q
  inside : Q ⊆ filled R X
  arcs : ∀ j, IsConnected (R j)
  blocks : ∀ i, IsClosed (X i) ∧ IsConnected (X i)
  apart : ∀ i j, i ≠ j → Disjoint (X i) (X j)
  fromBelow : ∀ i, (X i ∩ R (some i)).Nonempty
  upward : ∀ i, ∃ j, (X i ∩ R j).Nonempty ∧ ∀ k, j = some k → b i < b k
  root : R none ⊆ Q ∪ ⋃ i, X i
  loss : ∀ j, R (some j) ⊆ Q ∪ ⋃ i, ⋃ (_ : b i < b j), X i
  sides : ∀ i, ∀ p ∈ Q ∩ X i, ∃ T ⊆ Q ∩ X i, IsConnected T ∧ p ∈ T ∧
    (T ∩ R (some i)).Nonempty

theorem one_side {S U V : Set Plane} (c : IsConnected S)
    (u : IsClosed U) (v : IsClosed V) (sub : S ⊆ U ∪ V)
    (dis : Disjoint U V) : S ⊆ U ∨ S ⊆ V := by
  by_cases h : S ⊆ U
  · exact .inl h
  right
  obtain ⟨p,hp,miss⟩ := not_subset.mp h
  intro x hx
  by_contra bad
  obtain ⟨y,_,l,r⟩ := isPreconnected_closed_iff.mp c.2 U V u v sub
    ⟨x,hx,(sub hx).resolve_right bad⟩ ⟨p,hp,(sub hp).resolve_left miss⟩
  exact disjoint_left.mp dis l r

theorem Cuts.filled_connected (h : Cuts R X b Q) : IsConnected (filled R X) := by
  let Z := filled R X
  obtain ⟨x,hx⟩ := (h.arcs none).1
  have r (j) : R j ⊆ Z := (subset_iUnion R j).trans subset_union_left
  have t (i) : X i ⊆ Z := (subset_iUnion X i).trans subset_union_right
  let A := connectedComponentIn Z x
  have enlarge {T : Set Plane} (c : IsConnected T) (s : T ⊆ Z)
      (meet : (T ∩ A).Nonempty) : T ⊆ A := by
    obtain ⟨p,hp,pa⟩ := meet
    have e : A = connectedComponentIn Z p := connectedComponentIn_eq pa
    rw [e]
    exact c.2.subset_connectedComponentIn hp s
  have base : R none ⊆ A := (h.arcs none).2.subset_connectedComponentIn hx (r _)
  have all : ∀ i, R (some i) ⊆ A := by
    intro i
    by_contra bad
    let D := Finset.univ.filter fun j : Fin n => ¬ R (some j) ⊆ A
    obtain ⟨j,u,m⟩ := Finset.exists_max_image D b
      ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,bad⟩⟩
    obtain ⟨k,⟨p,px,pr⟩,rise⟩ := h.upward j
    have top : R k ⊆ A := by
      cases k with
      | none => exact base
      | some z =>
        by_contra miss
        exact not_le_of_gt (rise z rfl) (m z (Finset.mem_filter.mpr ⟨Finset.mem_univ _,miss⟩))
    have bank := enlarge (h.blocks j).2 (t j) ⟨p,px,top pr⟩
    obtain ⟨q,qx,qr⟩ := h.fromBelow j
    exact (Finset.mem_filter.mp u).2 (enlarge (h.arcs _) (r _) ⟨q,qr,bank qx⟩)
  have eq : Z = A := by
    refine Subset.antisymm ?_ (connectedComponentIn_subset Z x)
    apply union_subset
    · apply iUnion_subset
      rintro (_|i)
      · exact base
      exact all i
    · apply iUnion_subset
      intro i
      obtain ⟨p,px,pr⟩ := h.fromBelow i
      exact enlarge (h.blocks i).2 (t i) ⟨p,px,all i pr⟩
  change IsConnected Z
  exact eq.symm ▸ (show IsConnected A from isConnected_connectedComponentIn_iff.mpr (r _ hx))

end SmallCover.Draft.Mesh.Surgery

