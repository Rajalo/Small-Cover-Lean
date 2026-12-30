import SmallCover.Draft.SlitCycles

/-! The cut boundary inside a channel consists exactly of its two
vertical banks. Elsewhere the old and new regions agree locally. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Cycles
variable {n : ℕ} (D : Cycles n) (i : Fin n) {p : Plane}

theorem orig_parts : Parts D.P := by
  have make (S : Set Bar) (g : S.Finite) (sub : S ⊆ D.F) : Parts (unionOf S) := by
    induction S,g using Set.Finite.induction_on with
    | empty => simpa [unionOf] using Parts.empty
    | @insert z S _ _ ih =>
      have v := D.subd.pos z (sub (mem_insert _ _))
      rw [unionOf,biUnion_insert]
      exact .union (.basic (by linarith : (z.col:ℝ) < z.col+(1:ℝ)) (Int.cast_lt.mpr v))
        (ih (subset_insert _ _ |>.trans sub))
  exact make D.F D.subd.fin Subset.rfl

theorem new_parts : Parts D.Q :=
  D.orig_parts.cut_rectangles D.X (fun _ => ⟨_,_,_,_,rfl⟩)

theorem away (h : p ∉ ⋃ i, D.X i) : Near p D.Q D.P :=
  off_slits D.orig_parts.regular (slit_facts D.a D.b D.t).1 h

theorem alone (h : p ∈ D.X i) : Near p (slits D.a D.b D.t) (D.X i) := by
  let S := ⋃ j ∈ {j | j ≠ i}, D.X j
  have c : IsClosed S := (toFinite _).isClosed_biUnion (fun _ _ => plate_closed)
  have off : p ∉ S := by
    intro e
    obtain ⟨j,ne,w⟩ := mem_iUnion₂.mp e
    exact disjoint_left.mp (D.gap j i ne) w h
  filter_upwards [c.isOpen_compl.mem_nhds off] with q g
  refine ⟨?_,fun w => mem_iUnion.mpr ⟨i,w⟩⟩
  intro w
  obtain ⟨j,hj⟩ := mem_iUnion.mp w
  by_cases e : j = i
  · subst j; exact hj
  exact False.elim (g (mem_iUnion₂.mpr ⟨j,e,hj⟩))

theorem local_cut (h : p ∈ D.X i) :
    Near p D.Q (plate (D.a i) (D.l i) (D.b i) (D.t i) ∪
      plate (D.r i) ((D.a i:ℝ)+1) (D.b i) (D.t i)) := by
  obtain ⟨l,m,r⟩ := D.width i
  rw [← split_plate l m r (D.height i)]
  exact (D.subd.near_bar (D.present i) (D.channel_bar i h)).cut_eq (D.alone i h)

theorem banks (h : p ∈ D.X i) :
    p ∈ frontier D.Q ↔ p.1 = D.l i ∨ p.1 = D.r i := by
  obtain ⟨l,m,r⟩ := D.width i
  rw [D.rect,plate_mem] at h
  have e := D.local_cut i h
  rcases lt_or_ge p.1 (D.r i) with y|y
  · rw [(e.tr (at_left y)).rim,on_rim]
    exact ⟨fun g => .inl (le_antisymm g.1.2 h.1.1),
      fun g => ⟨⟨l.le.trans h.1.1,(g.resolve_right y.ne).le⟩,h.2,.inr (.inl (g.resolve_right y.ne))⟩⟩
  · rw [(e.tr (at_right (m.trans_le y))).rim,on_rim]
    have z := le_antisymm h.1.2 y
    exact iff_of_true ⟨⟨y,h.1.2.trans r.le⟩,h.2,.inl z⟩ (.inr z)

theorem rim_subset : frontier D.Q ⊆ filled D.R D.X := by
  intro p hp
  by_cases x : p ∈ ⋃ i, D.X i
  · exact .inr x
  have old := (D.away x).rim.mp hp
  change p ∈ frontier (unionOf D.F) at old
  rw [D.surface] at old
  obtain ⟨j,w⟩ := mem_iUnion.mp old
  left
  apply mem_iUnion.mpr
  cases j with
  | none => exact ⟨none,w⟩
  | some j => exact ⟨some j,(D.torn j w).resolve_right (fun a => x (mem_iUnion.mpr ⟨j,a⟩))⟩

theorem both {x : ℝ} (s : x = D.l i ∨ x = D.r i) :
    vert x (D.b i) (D.t i) ⊆ frontier D.Q ∩ D.X i := by
  rintro p ⟨(hx : p.1 = x),y⟩
  have u : x ∈ Icc (D.l i) (D.r i) := by
    rcases s with rfl|rfl
    · exact ⟨le_rfl,(D.width i).2.1.le⟩
    exact ⟨(D.width i).2.1.le,le_rfl⟩
  have h : p ∈ D.X i := ⟨hx.symm ▸ u,y⟩
  exact ⟨(D.banks i h).mpr (hx.symm ▸ s),h⟩

end Cycles

end SmallCover.Draft.Mesh.Surgery
