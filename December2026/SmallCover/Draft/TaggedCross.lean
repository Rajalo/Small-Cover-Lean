import SmallCover.Draft.MomentTags
import SmallCover.Draft.WireNames

/-! A separating affine functional forces an edge crossing to be exactly at its common endpoint. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {N : Type} {s : Finset N} {p : N → Space} {a b c d : N} {x : Space}

theorem vol_edge {u v : Space} (h : x ∈ segment ℝ u v) (z : Space) :
    vol u v z x = 0 := by
  obtain ⟨r,t,_,_,e,rfl⟩ := h
  rw [vol_combo _ _ _ _ _ _ _ e,vol_left,vol_second]
  ring

theorem Separate.point (h : Separate s p) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (ab : a ≠ b) (hx : p c ∈ segment ℝ (p a) (p b)) : c = a ∨ c = b := by
  by_contra! hn
  obtain ⟨z,_,g⟩ := h.cut a ha b hb a ha c hc ab.symm hn.1 hn.2 hn.1
  exact g (vol_edge hx z)

theorem Separate.hit (h : Separate s p) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (ab : a ≠ b) (cd : c ≠ d)
    (hx : x ∈ segment ℝ (p a) (p b)) (hy : x ∈ segment ℝ (p c) (p d))
    (na : d ≠ a) (nb : d ≠ b) : x = p c ∧ (c = a ∨ c = b) := by
  obtain ⟨z,g,f⟩ := h.cut a ha b hb c hc d hd ab.symm na nb cd.symm
  obtain ⟨r,t,_,_,e,rfl⟩ := hy
  have m := vol_edge hx z
  rw [vol_combo _ _ _ _ _ _ _ e,g,mul_zero,zero_add] at m
  have ht := (mul_eq_zero.mp m).resolve_right f
  have hr : r = 1 := by linarith
  simp only [ht,hr,one_smul,zero_smul,add_zero] at hx ⊢
  exact ⟨trivial,h.point ha hb hc ab hx⟩

theorem Separate.crossing (h : Separate s p) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (ab : a ≠ b) (cd : c ≠ d)
    (diff : ¬(a = c ∧ b = d)) (opp : ¬(a = d ∧ b = c))
    (hx : x ∈ segment ℝ (p a) (p b)) (hy : x ∈ segment ℝ (p c) (p d)) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = p v := by
  by_cases hc' : c = a ∨ c = b
  · have g : d ≠ a ∧ d ≠ b := by
      rcases hc' with rfl|rfl
      · exact ⟨cd.symm,fun e => diff ⟨rfl,e.symm⟩⟩
      exact ⟨fun e => opp ⟨e.symm,rfl⟩,cd.symm⟩
    obtain ⟨eq,_⟩ := h.hit ha hb hc hd ab cd hx hy g.1 g.2
    exact ⟨c,hc',Or.inl rfl,eq⟩
  rw [segment_symm] at hy
  obtain ⟨eq,t⟩ := h.hit ha hb hd hc ab cd.symm hx hy
    (fun z => hc' (Or.inl z)) (fun z => hc' (Or.inr z))
  exact ⟨d,t,Or.inr rfl,eq⟩

variable {E V : Type} [Fintype E] (H : E → Class → V) (A : Finset Class)
def activeNodes : Finset (Node E V) :=
  Finset.univ.image (fun w : Wire E A => (endpoints H w).1) ∪
  Finset.univ.image (fun w : Wire E A => (endpoints H w).2)

theorem active_count :
    (activeNodes H A).card ≤ 2 * Fintype.card (Wire E A) := by
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add
    (Finset.card_image_le.trans (le_of_eq (Finset.card_univ)))
    (Finset.card_image_le.trans (le_of_eq (Finset.card_univ))))

theorem active_ends (w : Wire E A) :
    (endpoints H w).1 ∈ activeNodes H A ∧ (endpoints H w).2 ∈ activeNodes H A :=
  ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w)),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))⟩

theorem embed_wires {ε : ℝ} {q : Node E V → Space}
    (close : ∀ u, near (ε/100) (q u) (nominal ε u)) (sep : Separate (activeNodes H A) q) :
    Embedded H A ε q := by
  have inc (w : Wire E A) := height_step H (wire_step H w)
  have nd (w : Wire E A) : (endpoints H w).1 ≠ (endpoints H w).2 :=
    fun e => (inc w).ne (congrArg height e)
  refine ⟨close,?_,?_⟩
  · intro w z diff x hx
    refine sep.crossing (active_ends H A w).1 (active_ends H A w).2
      (active_ends H A z).1 (active_ends H A z).2 (nd w) (nd z)
      (fun e => diff (wire_names H (Prod.ext e.1 e.2))) ?_ hx.1 hx.2
    rintro ⟨h₁,h₂⟩
    have g := inc w
    rw [h₁,h₂] at g
    exact (not_le_of_gt (inc z)) g.le
  intro e w ne hx
  exact ne (tip_only H e w (sep.point (active_ends H A w).1 (active_ends H A w).2
    (active_ends H A (.inl e)).1 (nd w) hx))

end SmallCover.Draft.Stars
