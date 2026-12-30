import SmallCover.Draft.FrameExample

/-! Proof that the closure convention gives exactly the three pieces
specified by the cut frame. The channel has center 17/40 and half-width
1/160 in the original units. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

namespace Frame


theorem mem_bar {p : Plane} {l r b t : ℤ} :
    p ∈ bar l r b t ↔ ((l:ℝ) ≤ p.1 ∧ p.1 ≤ r) ∧ ((b:ℝ) ≤ p.2 ∧ p.2 ≤ t) := Iff.rfl

theorem inner_bar {p : Plane} {l r b t : ℤ} :
    p ∈ interior (bar l r b t) ↔ ((l:ℝ) < p.1 ∧ p.1 < r) ∧ ((b:ℝ) < p.2 ∧ p.2 < t) := by
  simp only [bar,box,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]

theorem roof_inside {l r : ℤ} (h : 0 ≤ l) (g : r ≤ 320) : roof l r ⊆ before := by
  intro p hp
  exact .inr ⟨⟨(Int.cast_le.mpr h).trans hp.1.1,hp.1.2.trans (Int.cast_le.mpr g)⟩,hp.2⟩

theorem retained {S : Set Plane} (reg : regularJob S) (sub : S ⊆ before)
    (miss : ∀ p ∈ interior S, p ∉ trench) : S ⊆ cut before trench := by
  nth_rw 1 [← reg.2]
  exact closure_mono (fun p hp => ⟨interior_mono sub hp,miss p hp⟩)

theorem frame_cut : cut before trench = after := by
  apply Subset.antisymm
  · have cl : IsClosed after := after_regular.2 ▸ isClosed_closure
    apply closure_minimal _ cl
    rintro p ⟨hp,away⟩
    rcases interior_subset hp with u|u
    · exact .inl (.inl u)
    unfold roof at u
    change p ∉ roof 67 69 at away
    simp only [after,roof,mem_union,mem_bar] at away u ⊢
    push_cast at away u ⊢
    rcases le_total p.1 67 with h|h
    · exact .inl (.inr ⟨⟨u.1.1,h⟩,u.2⟩)
    exact .inr ⟨⟨le_of_not_gt (fun q => away ⟨⟨h,q.le⟩,u.2⟩),u.1.2⟩,u.2⟩
  · refine union_subset (union_subset ?_ ?_) ?_
    · apply retained base_regular subset_union_left
      intro p h a
      have b := interior_subset h
      simp only [base,floorStrip,postL,postR,mem_union,mem_bar] at b
      simp only [trench,roof,mem_bar] at a
      push_cast at a b
      rcases b with (g|g)|g <;> linarith
    · apply retained (bar_regular (by decide) (by decide)) (roof_inside (by decide) (by decide))
      intro p h a
      exact lt_irrefl _ (lt_of_le_of_lt a.1.1 (inner_bar.mp h).1.2)
    · apply retained (bar_regular (by decide) (by decide)) (roof_inside (by decide) (by decide))
      intro p h a
      exact lt_irrefl _ (lt_of_lt_of_le (inner_bar.mp h).1.1 a.1.2)

theorem slice {l r b t : ℤ} (h : l ≤ 160) (g : 160 ≤ r) :
    bar l r b t = bar l 160 b t ∪ bar 160 r b t := by
  ext p
  simp only [mem_union,mem_bar]
  constructor
  · intro u
    rcases le_total p.1 (↑(160:ℤ):ℝ) with a|a
    · exact .inl ⟨⟨u.1.1,a⟩,u.2⟩
    · exact .inr ⟨⟨a,u.1.2⟩,u.2⟩
  rintro (u|u)
  · exact ⟨⟨u.1.1,u.1.2.trans (Int.cast_le.mpr g)⟩,u.2⟩
  · exact ⟨⟨(Int.cast_le.mpr h).trans u.1.1,u.1.2⟩,u.2⟩

theorem before_union : before = wing 160 ∪ east := by
  unfold before base floorStrip wing east roof
  rw [slice (l:=0) (r:=320) (b:=0) (by decide) (by decide),
    slice (l:=0) (r:=320) (b:=112) (by decide) (by decide)]
  ac_rfl

theorem after_union : after = wing 67 ∪ east ∪ loose := by
  unfold after base floorStrip wing east loose roof
  rw [slice (l:=0) (r:=320) (b:=0) (by decide) (by decide),
    slice (l:=69) (r:=320) (b:=112) (by decide) (by decide)]
  ac_rfl

end Frame
end SmallCover.Draft.Mesh
