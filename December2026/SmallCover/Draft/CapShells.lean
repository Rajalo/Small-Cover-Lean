import SmallCover.Draft.CapKeys

/-! Each component of joined planar facets is on a single shell. If a cut has any matched pair, neither of its half spaces was empty. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Relation
variable {V D : Surface} {p : Blade} {f : Facet} {s : V.Id}
theorem owner (l : f ∈ faceList V) : ∃ i, f ∈ V.faces i := by
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp l
  exact ⟨i,m⟩
theorem shell_panel (ev : Embedded V) (l : f ∈ V.faces s) :
    panel f ⊆ frontier (V.C.inn s) := by
  rw [ev.mesh]
  exact fun _ h => mem_iUnion₂.mpr ⟨_,l,h⟩

theorem shell_group (ev : Embedded V) (l : f ∈ V.faces s) :
    unionPanels (cluster (flats V p) f) ⊆ frontier (V.C.inn s) := by
  refine iUnion₂_subset fun g m => ?_
  have path := (Finset.mem_filter.mp m).2
  clear m
  induction path with
  | refl => exact shell_panel ev l
  | @tail i j _ h ih =>
    obtain ⟨t,k⟩ := owner (flat_iff.mp h.1).1
    obtain ⟨z,a,b⟩ := h.2
    have q := V.C.rim_band (ih (subset_convexHull ℝ _ a))
    have w := V.C.rim_band (shell_panel ev k (subset_convexHull ℝ _ b))
    have eq : t = s := by
      by_contra ne
      exact disjoint_left.mp (V.C.separate t s ne) w q
    subst t; exact shell_panel ev k

theorem nonempty_half (ev : Embedded V) (l : f ∈ flats V p) : V.material.Nonempty := by
  have h := panel_boundary ev (flat_iff.mp l).1 (panel_corner f)
  obtain ⟨x,_,m⟩ := mem_closure_iff.mp h.1 univ isOpen_univ (mem_univ _)
  exact ⟨x,m⟩

structure Halves (D : Surface) (p : Blade) where
  get : Bool → Surface
  time : ℕ
  space : ℕ
  result : canSlice D p → ∀ u, Embedded (get u)
  shape : canSlice D p → ∀ u, (get u).material = D.material ∩ half p u

namespace Halves
variable (R : Halves D p) (h : canSlice D p)
def matchSet :=
  (flats (R.get false) p).filter fun f => ∃ g ∈ flats (R.get true) p,
    tagMin (flats (R.get false) p) f = tagMin (flats (R.get true) p) g
abbrev Index (R : Halves D p) := Fin R.matchSet.card
def lower (i : R.Index) := R.matchSet.toList[i.val]'(by rw [Finset.length_toList]; exact i.isLt)
theorem lower_spec (i : R.Index) : R.lower i ∈ R.matchSet := Finset.mem_toList.mp (List.getElem_mem _)
theorem selected (i) : R.lower i ∈ flats (R.get false) p :=
  (Finset.mem_filter.mp (R.lower_spec i)).1
theorem matching (i) : ∃ g ∈ flats (R.get true) p,
    tagMin (flats (R.get false) p) (R.lower i) = tagMin (flats (R.get true) p) g :=
  (Finset.mem_filter.mp (R.lower_spec i)).2
def upper (i) := (R.matching i).choose
theorem upper_spec (i) : R.upper i ∈ flats (R.get true) p := (R.matching i).choose_spec.1
def shell : ∀ u, R.Index → (R.get u).Id
  | false, i => (owner (flat_iff.mp (R.selected i)).1).choose
  | true, i => (owner (flat_iff.mp (R.upper_spec i)).1).choose

include h in
theorem across_of_match (i : R.Index) : acrossPlane D p := by
  rcases h.2 with ⟨u,a⟩|k
  · obtain ⟨x,b⟩ := nonempty_half (R.result h false) (R.selected i)
    obtain ⟨y,c⟩ := nonempty_half (R.result h true) (R.upper_spec i)
    have r := (R.shape h false).subset b
    have l := (R.shape h true).subset c
    cases u
    · exact ((show y p.1 < (p.2:ℝ) from a l.1).asymm l.2).elim
    exact ((show (p.2:ℝ) < x p.1 from a r.1).asymm r.2).elim
  exact k
end Halves

end SmallCover.Draft.Clip.Position
