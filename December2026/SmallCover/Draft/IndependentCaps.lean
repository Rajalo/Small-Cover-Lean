import SmallCover.Draft.CapShells

/-! The two subdivisions of the section can be unrelated. A lower cap and the upper cap of the same key belong to the same closed component. The charged operations are inciding corners, graph traversal, component minima and sorting. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
namespace Halves
variable {D : Surface} {p : Blade} (R : Halves D p) (h : canSlice D p)

def patch (i : R.Index) := panel (R.lower i) ∩ D.material
def slots := (faceList (R.get false)).length + (faceList (R.get true)).length

include h
theorem union_both (a : acrossPlane D p) :
    unionPanels (flats (R.get false) p) = unionPanels (flats (R.get true) p) :=
  (closed_section h.1 a (R.result h false) (R.shape h false)).trans
    (closed_section h.1 a (R.result h true) (R.shape h true)).symm

theorem patch_connected (i : R.Index) : IsConnected (R.patch i) := by
  have m := flat_iff.mp (R.selected i)
  have b := cap_open h.1 (R.across_of_match h i) (R.result h false) (R.shape h false) m.1 m.2
  exact (heart_dense _).1.subset_closure (subset_inter (heart_inside _) b)
    (inter_subset_left.trans (heart_dense _).2)

theorem patch_union : (⋃ i, R.patch i) = D.material ∩ plane p := by
  apply Subset.antisymm
  · exact iUnion_subset fun i _ m => ⟨m.2,(flat_iff.mp (R.selected i)).2 m.1⟩
  rintro x ⟨m,g⟩
  have a : acrossPlane D p := by
    rcases h.2 with ⟨u,k⟩|t
    · have w := k m
      have q : x p.1 = (p.2:ℝ) := g
      cases u <;> simp [half,q] at w
    exact t
  obtain ⟨f,l,k⟩ := mem_iUnion₂.mp (in_section (R.result h false) (R.shape h false) ⟨m,g⟩)
  have t : f ∈ R.matchSet := Finset.mem_filter.mpr ⟨l,
    has_match (R.result h false) (R.result h true) (R.union_both h a) l⟩
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr t)
  exact mem_iUnion.mpr ⟨⟨i,by rwa [Finset.length_toList] at hi⟩,k,m⟩

theorem patch_shell (u : Bool) (i : R.Index) :
    R.patch i ⊆ frontier ((R.get u).C.inn (R.shell u i)) := by
  cases u
  · exact inter_subset_left.trans (shell_panel (R.result h false)
      (owner (flat_iff.mp (R.selected i)).1).choose_spec)
  have eq := same_key (R.result h false) (R.result h true) (R.union_both h (R.across_of_match h i))
    (R.selected i) (R.upper_spec i) (R.matching i).choose_spec.2
  exact inter_subset_left.trans ((panels_mem (root_mem (R.selected i))).trans
    (eq.subset.trans (shell_group (R.result h true)
      (owner (flat_iff.mp (R.upper_spec i)).1).choose_spec)))

omit h in
def cut : Cut D p (canSlice D p) where
  get := R.get
  n := R.matchSet.card
  cap := R.patch
  face := R.shell
  shape := R.shape
  cover := R.patch_union
  connected := R.patch_connected
  onShell := R.patch_shell
  time := R.time + 1024 * sortCost R.slots
  space := R.space + 1024 * R.slots
end Halves

end SmallCover.Draft.Clip.Position
