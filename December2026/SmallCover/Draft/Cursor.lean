import SmallCover.Draft.AxisStream

/-! Successors in unions of half-open integer intervals. Each interval proposes at most one integer, regardless of diameter. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Finset
namespace Cursor
variable {α : Type} [LinearOrder α]
def past : Option α → α → Prop
  | none, _ => True
  | some a, x => a < x
def Correct (s : α → Prop) (q : Option α) : Option α → Prop
  | none => ∀ x, s x → past q x → False
  | some y => s y ∧ past q y ∧ ∀ x, s x → past q x → y ≤ x

def proposal (q : Option ℤ) (t : ℤ × ℤ) :=
  match q with
  | none => t.1
  | some i => max t.1 (i+1)
def pool (r : Finset (ℤ × ℤ)) (q : Option ℤ) :=
  (r.filter fun t => proposal q t < t.2).image (proposal q)
def jump (r : Finset (ℤ × ℤ)) (q : Option ℤ) :=
  if h : (pool r q).Nonempty then some ((pool r q).min' h) else none

theorem jump_spec (r : Finset (ℤ × ℤ)) (q : Option ℤ) :
    Correct (fun x => ∃ t ∈ r, t.1 ≤ x ∧ x < t.2) q (jump r q) := by
  have good (x) (h : ∃ t ∈ r, t.1 ≤ x ∧ x < t.2) (p : past q x) :
      ∃ y ∈ pool r q, y ≤ x := by
    obtain ⟨t,ht,a,b⟩ := h
    have e : proposal q t ≤ x := by cases q <;> simp [proposal,past] at * <;> omega
    exact ⟨_,mem_image_of_mem _ (mem_filter.mpr ⟨ht,e.trans_lt b⟩),e⟩
  unfold jump
  split
  · rename_i h
    obtain ⟨t,m,e⟩ := mem_image.mp (min'_mem (pool r q) h)
    refine ⟨⟨t,(mem_filter.mp m).1,?_,e ▸ (mem_filter.mp m).2⟩,?_,?_⟩
    · rw [← e]; cases q <;> simp [proposal]
    · rw [← e]; cases q <;> simp [proposal,past]
    intro x a p
    obtain ⟨y,hy,l⟩ := good x a p
    exact (min'_le _ _ hy).trans l
  rename_i h
  intro x hx p
  obtain ⟨y,hy,_⟩ := good x hx p
  exact h ⟨_,hy⟩

def axis (b : ℕ) (D : Surface) (d : Fin 3) := jump (D.intervals d b)
theorem axis_spec {b : ℕ} (hb : 0 < b) (D : Surface) (d : Fin 3) (q : Option ℤ) :
    Correct (fun x => (slice D.material b d x).Nonempty) q (axis b D d q) := by
  simp_rw [D.intervals_spec d hb]
  exact jump_spec _ _
end Cursor

end SmallCover.Draft.Clip
