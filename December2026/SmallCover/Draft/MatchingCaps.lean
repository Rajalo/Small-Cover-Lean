import SmallCover.Draft.SplitOrientation

/-! No cap labels or separate index maps are required. Intersect the two output face lists by reverse orientation and recover the shell tags of the matching records. The intersection is charged by comparison sorting of the tagged arrays. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
structure PairOutput (D : Surface) (p : Blade) where
  get : Bool → Surface
  time : ℕ
  space : ℕ
  result : canSlice D p → ∀ u, Embedded (get u)
  shape : canSlice D p → ∀ u, (get u).material = D.material ∩ half p u
  agree : canSlice D p → ∀ f ∈ faceList (get false), panel f ⊆ plane p →
    (panel f ∩ D.material).Nonempty → reverse f ∈ faceList (get true)

namespace PairOutput
variable {D : Surface} {p : Blade} (R : PairOutput D p)
def common := (faceList (R.get false)).filter (fun f => decide (reverse f ∈ faceList (R.get true)))
def amount := (faceList (R.get false)).length + (faceList (R.get true)).length
def tri := R.common.get

theorem shared (i) :
    R.tri i ∈ faceList (R.get false) ∧ reverse (R.tri i) ∈ faceList (R.get true) := by
  have h := List.mem_filter.mp (List.get_mem R.common i)
  exact ⟨h.1,of_decide_eq_true h.2⟩

theorem tag_exists (u i) : ∃ s, orient (R.tri i) u ∈ (R.get u).faces s := by
  have h : orient (R.tri i) u ∈ faceList (R.get u) := by
    cases u
    · exact (R.shared i).1
    exact (R.shared i).2
  obtain ⟨s,_,m⟩ := List.mem_flatMap.mp h
  exact ⟨s,m⟩

def tag (u i) := (R.tag_exists u i).choose
theorem occurrence (u i) : orient (R.tri i) u ∈ (R.get u).faces (R.tag u i) :=
  (R.tag_exists u i).choose_spec

variable (h : canSlice D p)
include h in
theorem in_plane (i) : panel (R.tri i) ⊆ plane p :=
  shared_flat (R.result h false) (R.result h true) (R.shape h false)
    (R.shape h true) (R.shared i).1 (R.shared i).2

include h in
theorem source (f) (m : f ∈ faceList (R.get false)) :
    panel f ⊆ frontier D.material ∨ ∃ i, f = R.tri i := by
  rcases flat_or_old (R.result h false) (R.shape h false) m with l|⟨g,a⟩
  · exact Or.inl l
  have t : f ∈ R.common := List.mem_filter.mpr ⟨m,decide_eq_true (R.agree h f m g a)⟩
  obtain ⟨i,e⟩ := List.mem_iff_get.mp t
  exact Or.inr ⟨i,e.symm⟩

def marked : Marked D p where
  get := R.get
  n := R.common.length
  tri := R.tri
  shell := R.tag
  time := R.time + 128*sortCost R.amount
  space := R.space + 128*R.amount
  result := R.result
  shape := R.shape
  record _ := R.occurrence
  coplanar := R.in_plane
  direction h i u := direction_of_shape (R.result h u) (R.shape h u)
    (Marked.listed (R.occurrence u i)) ((orient_panel _ _).subset.trans (R.in_plane h i))
  provenance := R.source
end PairOutput

end SmallCover.Draft.Clip.Position
