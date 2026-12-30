import SmallCover.Draft.PlanarReduction

/-! Finite unions of rectangular pieces. The closure of a finite
union of open rectangles is represented by the union of the closures
of its nonempty members. This also handles jobs with unused slots. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

inductive OpenRects : Set Plane → Prop
  | empty : OpenRects ∅
  | basic (l r b t : ℝ) : OpenRects (Ioo l r ×ˢ Ioo b t)
  | union {U V} : OpenRects U → OpenRects V → OpenRects (U ∪ V)

inductive Parts : Set Plane → Prop
  | empty : Parts ∅
  | basic {l r b t : ℝ} (hl : l < r) (hb : b < t) : Parts (Icc l r ×ˢ Icc b t)
  | union {U V} : Parts U → Parts V → Parts (U ∪ V)

variable {U V : Set Plane}

theorem OpenRects.opened (h : OpenRects U) : IsOpen U := by
  induction h with
  | empty => exact isOpen_empty
  | basic => exact isOpen_Ioo.prod isOpen_Ioo
  | union _ _ a b => exact a.union b

theorem rectangle_closure {l r b t : ℝ} (hl : l < r) (hb : b < t) :
    closure (Ioo l r ×ˢ Ioo b t : Set Plane) = Icc l r ×ˢ Icc b t := by
  rw [closure_prod_eq,closure_Ioo hl.ne,closure_Ioo hb.ne]

theorem OpenRects.parts (h : OpenRects U) : Parts (closure U) := by
  induction h with
  | empty => rw [closure_empty]; exact .empty
  | basic l r b t =>
    by_cases h : l < r ∧ b < t
    · rw [rectangle_closure h.1 h.2]; exact .basic h.1 h.2
    · have e : (Ioo l r ×ˢ Ioo b t : Set Plane) = ∅ := by
        apply Subset.antisymm _ (empty_subset _)
        exact fun _ g => False.elim (h ⟨g.1.1.trans g.1.2,g.2.1.trans g.2.2⟩)
      rw [e,closure_empty]; exact .empty
  | union _ _ a b => rw [closure_union]; exact .union a b

theorem Parts.witness (h : Parts U) : ∃ W, OpenRects W ∧ closure W = U := by
  induction h with
  | empty => exact ⟨_,.empty,closure_empty⟩
  | basic a b => exact ⟨_,.basic _ _ _ _,rectangle_closure a b⟩
  | union _ _ a b =>
    obtain ⟨W,g,rfl⟩ := a
    obtain ⟨Z,j,rfl⟩ := b
    exact ⟨_,.union g j,closure_union⟩

theorem Parts.closed (h : Parts U) : IsClosed U := by
  obtain ⟨W,_,rfl⟩ := h.witness
  exact isClosed_closure

theorem Parts.regular (h : Parts U) : closure (interior U) = U := by
  apply Subset.antisymm (closure_minimal interior_subset h.closed)
  obtain ⟨W,g,rfl⟩ := h.witness
  exact closure_mono (interior_maximal subset_closure g.opened)

theorem OpenRects.restrict (h : OpenRects U) (u v w z : ℝ) :
    OpenRects (U ∩ (Ioo u v ×ˢ Ioo w z)) := by
  induction h with
  | empty => rw [empty_inter]; exact .empty
  | basic l r b t =>
    have e : ((Ioo l r ×ˢ Ioo b t) ∩ (Ioo u v ×ˢ Ioo w z) : Set Plane) =
        Ioo (max l u) (min r v) ×ˢ Ioo (max b w) (min t z) := by
      ext p
      simp only [mem_inter_iff,mem_prod,mem_Ioo,max_lt_iff,lt_min_iff]
      tauto
    rw [e]
    exact .basic .. 
  | union _ _ a b => rw [union_inter_distrib_right]; exact .union a b

theorem OpenRects.subtract (h : OpenRects U) (u v w z : ℝ) :
    OpenRects (U \ (Icc u v ×ˢ Icc w z)) := by
  induction h with
  | empty => rw [empty_diff]; exact .empty
  | basic l r b t =>
    have e : ((Ioo l r ×ˢ Ioo b t) \ (Icc u v ×ˢ Icc w z) : Set Plane) =
        (Ioo l (min r u) ×ˢ Ioo b t) ∪ (Ioo (max l v) r ×ˢ Ioo b t) ∪
        (Ioo l r ×ˢ Ioo b (min t w)) ∪ (Ioo l r ×ˢ Ioo (max b z) t) := by
      ext p
      simp only [mem_diff,mem_union,mem_prod,mem_Ioo,mem_Icc,max_lt_iff,lt_min_iff]
      constructor
      · rintro ⟨⟨⟨a,c⟩,d,f⟩,out⟩
        by_cases x : p.1 < u
        · exact .inl (.inl (.inl ⟨⟨a,c,x⟩,d,f⟩))
        by_cases y : v < p.1
        · exact .inl (.inl (.inr ⟨⟨⟨a,y⟩,c⟩,d,f⟩))
        by_cases q : p.2 < w
        · exact .inl (.inr ⟨⟨a,c⟩,d,f,q⟩)
        have g : z < p.2 := lt_of_not_ge fun g =>
          out ⟨⟨le_of_not_gt x,le_of_not_gt y⟩,le_of_not_gt q,g⟩
        exact .inr ⟨⟨a,c⟩,⟨d,g⟩,f⟩
      · rintro (((⟨⟨a,c,x⟩,d,f⟩|⟨⟨⟨a,x⟩,c⟩,d,f⟩)|⟨⟨a,c⟩,d,f,x⟩)|⟨⟨a,c⟩,⟨d,x⟩,f⟩) <;>
          exact ⟨⟨⟨a,c⟩,d,f⟩,by rintro ⟨⟨h1,h2⟩,h3,h4⟩; linarith⟩
    rw [e]
    exact .union (.union (.union (.basic ..) (.basic ..)) (.basic ..)) (.basic ..)
  | union _ _ a b => rw [union_diff_distrib]; exact .union a b

theorem OpenRects.remove {I : Type} {s : Set I} (fin : s.Finite)
    {f : I → Set Plane} (rect : ∀ i, ∃ l r b t : ℝ, f i = Icc l r ×ˢ Icc b t)
    (h : OpenRects U) : OpenRects (U \ (⋃ i ∈ s, f i)) := by
  induction s, fin using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert i s _ _ ih =>
    obtain ⟨l,r,b,t,g⟩ := rect i
    have e : (U \ (⋃ j ∈ insert i s, f j)) = (U \ (⋃ j ∈ s, f j)) \ f i := by
      ext x
      simp only [biUnion_insert,mem_diff,mem_union]
      tauto
    rw [e,g]
    exact ih.subtract .. 

theorem Parts.cut_rectangles {I : Type} [Finite I] (p : Parts U) (f : I → Set Plane)
    (rect : ∀ i, ∃ l r b t : ℝ, f i = Icc l r ×ˢ Icc b t) : Parts (cut U (⋃ i, f i)) := by
  obtain ⟨W,g,e⟩ := p.witness
  have h : OpenRects (W \ ⋃ i, f i) := by
    simpa using OpenRects.remove (finite_univ : (univ : Set I).Finite) rect g
  have cl : IsClosed (⋃ i, f i) := by
    apply isClosed_iUnion_of_finite
    intro i
    obtain ⟨_,_,_,_,j⟩ := rect i
    rw [j]
    exact isClosed_Icc.prod isClosed_Icc
  have sub : W ⊆ U := e ▸ subset_closure
  have eq : cut U (⋃ i, f i) = closure (W \ ⋃ i, f i) := by
    apply Subset.antisymm
    · apply closure_minimal _ isClosed_closure
      intro x hx
      rw [diff_eq,inter_comm]
      exact cl.isOpen_compl.inter_closure ⟨hx.2,e.symm ▸ interior_subset hx.1⟩
    · exact closure_mono (fun _ hx => ⟨interior_maximal sub g.opened hx.1,hx.2⟩)
  rw [eq]
  exact h.parts

end SmallCover.Draft.Mesh
