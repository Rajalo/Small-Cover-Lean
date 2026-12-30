import SmallCover.Draft.Subwindows

/-! A finite face graph determines both the closed candidate set and
the incidence test in either direction. Candidate labels may repeat
inside a graph component, and no candidate is lost at a grid boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

variable {I : Type*} {A : I → Set (Pt d)} {k : I → Index d} {a : Index d} {b : ℕ}

theorem Atoms.inhabited (h : Atoms S k A) (i : I) : (A i).Nonempty := by
  obtain ⟨p,hp,e⟩ := h.component i
  exact ⟨p,e.symm ▸ mem_connectedComponentIn hp⟩

def graphPiece (S : Set (Pt d)) (k : I → Index d) (A : I → Set (Pt d)) (b : ℕ)
    (a : Index d) (i : kept k b a) :=
  closure (⋃ j : kept k b a, ⋃ _ : ReflTransGen (induced S k A b a) i j, A j.val)

variable [Fintype I]

theorem window_index (h : Atoms S k A) (op : IsOpen S) (hx : x ∈ S ∩ win b a) :
    ∃ i : kept k b a, x ∈ closure (A i.val) := by
  have e := (h.restrict b a).dense (op.inter (win_open b a)) hx
  rw [closure_iUnion_of_finite] at e
  exact mem_iUnion.mp e

theorem piece_component (h : Atoms S k A) (op : IsOpen S) {i : kept k b a}
    (hx : x ∈ S ∩ win b a) (hi : x ∈ closure (A i.val)) :
    graphPiece S k A b a i = closure (connectedComponentIn (S ∩ win b a) x) := by
  unfold graphPiece
  apply Subset.antisymm
  · apply closure_mono
    intro p hp
    obtain ⟨j,u,v⟩ := mem_iUnion₂.mp hp
    have l : p ∈ S ∩ win b a := ((h.restrict b a).inside j v).1
    exact (window_paths h op (i:=i) (j:=j) ⟨hx,hi⟩ ⟨l,subset_closure v⟩).mpr u
  · apply closure_minimal _ isClosed_closure
    intro p hp
    have l := connectedComponentIn_subset _ _ hp
    obtain ⟨j,hj⟩ := window_index h op l
    have u := (window_paths h op (i:=i) (j:=j) ⟨hx,hi⟩ ⟨l,hj⟩).mp hp
    exact closure_mono (fun _ v => mem_iUnion₂.mpr ⟨j,u,v⟩) hj

theorem candidate_incidence (h : Atoms S k A) (op : IsOpen S) (i j : kept k b a) :
    (A j.val ⊆ graphPiece S k A b a i) ↔ ReflTransGen (induced S k A b a) i j := by
  constructor
  · intro sub
    obtain ⟨u,hu⟩ := h.inhabited i.val
    obtain ⟨v,hv⟩ := h.inhabited j.val
    have p := ((h.restrict b a).inside i hu).1
    have q := ((h.restrict b a).inside j hv).1
    have t := sub hv
    rw [piece_component h op p (subset_closure hu)] at t
    have openV : IsOpen (connectedComponentIn (S ∩ win b a) v) :=
      (op.inter (win_open b a)).connectedComponentIn
    obtain ⟨w,wv,wu⟩ := mem_closure_iff.mp t _ openV (mem_connectedComponentIn q)
    have g := (connectedComponentIn_eq wu).trans (connectedComponentIn_eq wv).symm
    exact (window_paths h op (i:=i) (j:=j) ⟨p,subset_closure hu⟩ ⟨q,subset_closure hv⟩).mp
      (by rw [g]; exact mem_connectedComponentIn q)
  intro reach _ hv
  exact subset_closure (mem_iUnion₂.mpr ⟨j,reach,hv⟩)

theorem window_candidates {P : Set (Pt d)} (h : Atoms (interior P) k A) (b : ℕ) (a : Index d) :
    range (graphPiece (interior P) k A b a) =
      {U | ∃ p ∈ interior P ∩ win b a, U = region P b a p} := by
  ext U
  constructor
  · rintro ⟨i,rfl⟩
    obtain ⟨p,hp⟩ := h.inhabited i.val
    have u := ((h.restrict b a).inside i hp).1
    exact ⟨p,u,piece_component h isOpen_interior u (subset_closure hp)⟩
  rintro ⟨p,hp,rfl⟩
  obtain ⟨i,u⟩ := window_index h isOpen_interior hp
  exact ⟨i,piece_component h isOpen_interior hp u⟩

end SmallCover.Draft.Grid
