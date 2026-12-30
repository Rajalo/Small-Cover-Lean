import SmallCover.Draft.ShellDual

/-! The innermost chamber on the bounded side of each positively oriented shell is exactly one component of the open material. Every component is returned once. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Stars
variable {W M : Set Space}
theorem restrict_room (op : IsOpen M) (w : W = M ∪ (closure M)ᶜ) {x} (hx : x ∈ M) :
    connectedComponentIn W x = connectedComponentIn M x := by
  have le : M ⊆ W := by rw [w]; exact subset_union_left
  have a := isConnected_connectedComponentIn_iff.mpr (le hx)
  have sub := connectedComponentIn_subset W x
  have b : connectedComponentIn W x ⊆ M :=
    (a.isPreconnected.subset_or_subset op isClosed_closure.isOpen_compl
      (disjoint_left.mpr fun _ h g => g (subset_closure h)) (sub.trans w.subset)).resolve_right
        (fun t => t (mem_connectedComponentIn (le hx)) (subset_closure hx))
  exact (a.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn (le hx)) b).antisymm
    (connectedComponentIn_mono x le)

namespace Collars
variable {S : Type} [Finite S] (F : Collars S)

omit [Finite S] in
theorem material_room (op : IsOpen M) (w : F.free = M ∪ (closure M)ᶜ)
    (R : ↥(rooms F.free)) {x} (h : x ∈ R.val) (m : x ∈ M) :
    R.val ∈ rooms M := by
  obtain ⟨y,_,e⟩ := R.property
  rw [e] at h
  exact ⟨x,m,e.trans ((connectedComponentIn_eq h).trans (restrict_room op w m))⟩

theorem shell_atoms (op : IsOpen M) (w : F.free = M ∪ (closure M)ᶜ) (ex : F.base ∉ M)
    (positive : S → Prop) (sign : ∀ s, positive s ↔ (F.band s ∩ F.inn s ∩ M).Nonempty) :
    Set.BijOn (fun s => (F.inner s).val) {s | positive s} (rooms M) := by
  have side (s) (a : positive s) : (F.inner s).val ∈ rooms M := by
    obtain ⟨x,f,m⟩ := (sign s).mp a
    exact F.material_room op w _ (F.inner_sub s f) m
  refine ⟨side,?_,?_⟩
  · intro s _ t _ e
    exact unique_parent F.diagram F.access (Subtype.ext e)
  rintro U ⟨x,hx,rfl⟩
  have xw : x ∈ F.free := by rw [w]; exact Or.inl hx
  let R : ↥(rooms F.free) := ⟨_,x,xw,rfl⟩
  have eq : R.val = connectedComponentIn M x := restrict_room op w hx
  have sub : R.val ⊆ M := eq.subset.trans (connectedComponentIn_subset M x)
  have ne : R ≠ F.diagram.outside := by
    intro e
    apply ex
    apply sub
    rw [e]
    exact mem_connectedComponentIn (show F.base ∈ F.free from mem_iInter.mpr fun s =>
      Or.inr (F.farSide s))
  obtain ⟨s,es⟩ := has_parent F.diagram F.access R ne
  change F.inner s = R at es
  obtain ⟨y,hy⟩ := (F.twoIn s).nonempty
  have inside : y ∈ M := sub (es ▸ F.inner_sub s hy)
  exact ⟨s,(sign s).mpr ⟨y,hy,inside⟩,(congrArg Subtype.val es).trans eq⟩

theorem atom_records (op : IsOpen M) (w : F.free = M ∪ (closure M)ᶜ) (ex : F.base ∉ M) :
    (rooms M).Finite ∧ (rooms M).ncard ≤ Nat.card S := by
  let pos := fun s => (F.band s ∩ F.inn s ∩ M).Nonempty
  let T := {s | pos s}
  have bi := F.shell_atoms op w ex pos (fun _ => Iff.rfl)
  have fin : T.Finite := Set.toFinite _
  have sub : T ⊆ univ := subset_univ _
  refine ⟨bi.image_eq ▸ fin.image _,?_⟩
  rw [← bi.image_eq]
  apply (Set.ncard_image_le (s := T) (f := fun s => (F.inner s).val) fin).trans
  simpa only [Set.ncard_univ] using (Set.ncard_le_ncard sub (Set.toFinite _))
end Collars

end SmallCover.Draft.Clip
