import Mathlib.Data.Fintype.Option
import SmallCover.Draft.ShellCollar

/-! The dual graph is connected even if the number of rooms is not supplied. A coloring invariant across each collar partitions all of space into complementary open sets. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Stars Relation
namespace Collars
variable {S : Type} [Finite S] (F : Collars S)

theorem incident {s : S} {R : ↥(rooms F.free)} {x} (hx : x ∈ R.val)
    (e : x ∈ F.band s) : R = F.inner s ∨ R = F.outer s := by
  rcases mem_iInter.mp ((room_info F.free_open R).2.2 hx) s with h|h
  · exact Or.inl (room_unique hx (F.inner_sub s ⟨e,h⟩))
  exact Or.inr (room_unique hx (F.outer_sub s ⟨e,h⟩))

def paint (p : ↥(rooms F.free) → Prop) : Set Space :=
  (⋃ R, ⋃ (_ : p R), R.val) ∪ (⋃ s, ⋃ (_ : p (F.inner s)), F.band s)
theorem paint_open (p) : IsOpen (F.paint p) :=
  (isOpen_iUnion fun R => isOpen_iUnion fun _ => (room_info F.free_open R).1).union
    (isOpen_iUnion fun s => isOpen_iUnion fun _ => F.wide s)
omit [Finite S] in
theorem paint_mem (p) (x) : x ∈ F.paint p ↔
    (∃ R : ↥(rooms F.free), p R ∧ x ∈ R.val) ∨ (∃ s, p (F.inner s) ∧ x ∈ F.band s) := by
  simp [paint]
omit [Finite S] in
theorem colors (p) : (univ : Set Space) ⊆ F.paint p ∪ F.paint (fun c => ¬p c) := by
  intro x _
  rw [mem_union,F.paint_mem,F.paint_mem]
  by_cases hx : x ∈ F.free
  · let R : ↥(rooms F.free) := ⟨_,x,hx,rfl⟩
    have a : x ∈ R.val := mem_connectedComponentIn hx
    by_cases g : p R
    · exact .inl (.inl ⟨_,g,a⟩)
    exact .inr (.inl ⟨_,g,a⟩)
  rw [free,mem_iInter] at hx
  push_neg at hx
  obtain ⟨s,e⟩ := hx
  have m := F.surrounds s e
  by_cases g : p (F.inner s)
  · exact .inl (.inr ⟨s,g,m⟩)
  exact .inr (.inr ⟨s,g,m⟩)

theorem distinct_paint (p) (h : ∀ s, p (F.inner s) ↔ p (F.outer s)) :
    Disjoint (F.paint p) (F.paint (fun c => ¬p c)) := by
  have eq {x : Space} {R : ↥(rooms F.free)} {s}
      (r : x ∈ R.val) (b : x ∈ F.band s) : p R ↔ p (F.inner s) := by
    rcases F.incident r b with rfl|rfl
    · exact Iff.rfl
    exact (h _).symm
  apply disjoint_left.mpr
  intro x a b
  rcases (F.paint_mem _ _).mp a with ⟨R,hr,r⟩|⟨s,hs,u⟩ <;>
    rcases (F.paint_mem _ _).mp b with ⟨T,ht,t⟩|⟨k,hk,v⟩
  · exact ht ((room_unique r t) ▸ hr)
  · exact hk ((eq r v).mp hr)
  · exact ht ((eq t u).mpr hs)
  by_cases g : s = k
  · subst k
    contradiction
  exact disjoint_left.mp (F.separate _ _ g) u v

theorem access : Accessible F.diagram := by
  let p := ReflTransGen (step F.diagram) F.diagram.outside
  have flip (s) : p (F.inner s) ↔ p (F.outer s) :=
    ⟨fun h => h.tail ⟨s,Or.inr ⟨rfl,rfl⟩⟩,fun h => h.tail ⟨s,Or.inl ⟨rfl,rfl⟩⟩⟩
  have e := F.distinct_paint p flip
  have all := isPreconnected_univ.subset_or_subset (F.paint_open _) (F.paint_open _) e (F.colors p)
  have has {q : ↥(rooms F.free) → Prop} {R} (h : q R) : (F.paint q).Nonempty := by
    obtain ⟨x,hx⟩ := (room_info F.free_open R).2.1.nonempty
    exact ⟨x,(F.paint_mem _ _).mpr (Or.inl ⟨R,h,hx⟩)⟩
  intro R
  by_contra hn
  rcases all with a|a
  · obtain ⟨x,hx⟩ := has (q:=fun c => ¬p c) (R:=R) hn
    exact disjoint_left.mp e (a (mem_univ x)) hx
  obtain ⟨x,hx⟩ := has (q:=p) (R:=F.diagram.outside) .refl
  exact disjoint_left.mp e hx (a (mem_univ x))

theorem room_count : Finite ↥(rooms F.free) := by
  letI := Fintype.ofFinite S
  let name : Option S → ↥(rooms F.free) := fun o => o.elim F.diagram.outside F.inner
  apply Finite.of_surjective name
  intro R
  by_cases e : R = F.diagram.outside
  · exact ⟨none,e.symm⟩
  obtain ⟨s,g⟩ := has_parent F.diagram F.access R e
  exact ⟨some s,g⟩
end Collars

end SmallCover.Draft.Clip
