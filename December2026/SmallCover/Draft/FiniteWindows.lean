import SmallCover.Draft.PublishedExchange
import SmallCover.Draft.Voxels

/-! A finite family of all complete pieces of all relevant squares. Integer grid units are used throughout. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set
variable {d q : ℕ} {P U A : Set (Pt d)} {x : Pt d}
/-- Finite convex cells (of any dimension) of the open material and
an integer bounding box. For a polygon this is the open subdivision. -/
structure Cells (P : Set (Pt d)) where
  S : Finset (Set (Pt d))
  cells : ∀ s ∈ S, Convex ℝ s ∧ s ⊆ interior P
  covers : ∀ x ∈ interior P, ∃ s ∈ S, x ∈ s
  H : ℤ
  bound : ∀ x ∈ interior P, ∀ i, -(H:ℝ) ≤ x i ∧ x i ≤ H

def pieces (P : Set (Pt d)) (q : ℕ) (U : Set (Pt d)) : Set (Set (Pt d)) :=
  {A | ∃ z, (U ∩ win q z).Nonempty ∧ ∃ y ∈ interior P ∩ win q z, A = region P q z y}

theorem family_finite (T : Cells P) (q : ℕ) (U : Set (Pt d)) :
    (pieces P q U).Finite := by
  let Z := Fin d → ↥(Finset.Icc (-T.H - q - 1) T.H)
  let idx (z : Z) : Index d := fun i => (z i).val
  let J := {p : Z × ↥T.S // (p.2.val ∩ win q (idx p.1)).Nonempty}
  let f (p : J) := region P q (idx p.val.1) (Classical.choose p.property)
  apply (finite_range f).subset
  rintro _ ⟨z,_,y,hy,rfl⟩
  have hz (i : Fin d) : z i ∈ Finset.Icc (-T.H - q - 1) T.H := by
    rw [Finset.mem_Icc]
    have hl : -(T.H:ℝ) - q - 1 ≤ z i := by linarith [(hy.2 i).2,(T.bound y hy.1 i).1]
    have hu : (z i:ℝ) ≤ T.H := (hy.2 i).1.le.trans (T.bound y hy.1 i).2
    exact_mod_cast And.intro hl hu
  obtain ⟨s,hs,ys⟩ := T.covers y hy.1
  let p : J := ⟨(fun i => ⟨z i,hz i⟩,⟨s,hs⟩), y,ys,hy.2⟩
  have cv : Convex ℝ (win q z) := by
    intro u hu v hv a b ha hb he i
    exact convex_Ioo (𝕜:=ℝ) (z i:ℝ) (z i + (q:ℝ) + 1) (hu i) (hv i) ha hb he
  have h : s ∩ win q z ⊆ connectedComponentIn (interior P ∩ win q z) y :=
    ((T.cells s hs).1.inter cv).isPreconnected.subset_connectedComponentIn
      ⟨ys,hy.2⟩ (inter_subset_inter_left_or_right (T.cells s hs).2)
  exact ⟨p,congrArg closure (connectedComponentIn_eq (h (Classical.choose_spec p.property))).symm⟩
  where
    inter_subset_inter_left_or_right {B C D : Set (Pt d)} (h : B ⊆ C) :
        B ∩ D ⊆ C ∩ D := fun _ e => ⟨h e.1,e.2⟩

theorem piece_closed (ha : A ∈ pieces P q U) : IsClosed A := by
  obtain ⟨_,_,_,_,rfl⟩ := ha
  exact isClosed_closure

theorem piece_good (ha : A ∈ pieces P q U) : Good P ((q:ℝ)+1) A := by
  obtain ⟨z,_,y,h,rfl⟩ := ha
  have hs := connectedComponentIn_subset (interior P ∩ win q z) y
  refine ⟨fun i => z i,_,(isOpen_interior.inter (win_open q z)).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr h,hs.trans inter_subset_left,?_,rfl⟩
  exact fun _ h i => ⟨((hs h).2 i).1.le,by linarith [((hs h).2 i).2]⟩

theorem piece_batch (ha : A ∈ pieces P q U) (hx : x ∈ interior P ∩ off d) (h : x ∈ A) :
    A ∈ batch P q x ∧ x ∈ interior A := by
  obtain ⟨z,_,y,_,rfl⟩ := ha
  have hw := base_off_window hx.2 h
  rw [same_region hx h]
  obtain ⟨j,hj⟩ := (placements hx.2 _).mp hw
  refine ⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by rw [hj]⟩,?_⟩
  exact interior_maximal subset_closure (isOpen_interior.inter (win_open q z)).connectedComponentIn
    (mem_connectedComponentIn ⟨hx.1,hw⟩)

theorem batch_piece (hx : x ∈ interior P ∩ off d) (hu : x ∈ U) (h : A ∈ batch P q x) :
    A ∈ pieces P q U ∧ x ∈ A := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
  have hw := (placements (b:=q) hx.2 _).mpr ⟨j,rfl⟩
  exact ⟨⟨_,⟨x,hu,hw⟩,x,⟨hx.1,hw⟩,rfl⟩,subset_closure (mem_connectedComponentIn ⟨hx.1,hw⟩)⟩

theorem all_pieces_cover (T : Cells P) (reg : closure (interior P) = P) (q : ℕ) :
    P ⊆ ⋃ A ∈ pieces P q univ, A := by
  have hc := (family_finite T q univ).isClosed_biUnion (fun _ h => piece_closed h)
  conv_lhs => rw [← reg]
  apply closure_minimal _ hc
  refine (dense_off.open_subset_closure_inter isOpen_interior).trans (closure_minimal ?_ hc)
  intro x hx
  let j : Fin d → Fin (q+1) := fun _ => 0
  have ha := batch_piece (P:=P) hx (mem_univ x)
    (show region P q (pos x j) x ∈ batch P q x from Finset.mem_image_of_mem _ (Finset.mem_univ j))
  exact mem_iUnion₂.mpr ⟨_,ha.1,ha.2⟩

end SmallCover.Draft.Grid
