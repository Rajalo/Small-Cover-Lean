import SmallCover.Draft.Cursor

/-! Compose two increasing streams. A rollover skips directly to the next occupied parent and opens its first child. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
variable {α β : Type} [LinearOrder α] [LinearOrder β]
def restart (f : Option α → Option α) (g : α → Option β → Option β) (q : Option α) :=
  (f q).bind fun a => (g a none).map fun b => toLex (a,b)
def advance (f : Option α → Option α) (g : α → Option β → Option β) :
    Option (α ×ₗ β) → Option (α ×ₗ β)
  | none => restart f g none
  | some z =>
    let a := (ofLex z).1
    match g a (some (ofLex z).2) with
    | some y => some (toLex (a,y))
    | none => restart f g (some a)

variable {s : α → Prop} {t : α → β → Prop} {f : Option α → Option α}
  {g : α → Option β → Option β}
  (p : ∀ x, s x ↔ ∃ y, t x y)
  (h : ∀ a, Correct s a (f a)) (k : ∀ a b, Correct (t a) b (g a b))

def pair (t : α → β → Prop) (z : α ×ₗ β) := t (ofLex z).1 (ofLex z).2
include p h k
theorem restart_spec (q : Option (α ×ₗ β)) (w : Option α)
    (e : ∀ x y, t x y → (past q (toLex (x,y)) ↔ past w x)) :
    Correct (pair t) q (restart f g w) := by
  unfold restart
  have a := h w
  cases hf : f w with
  | none =>
    rw [hf] at a
    intro z m l
    exact a _ ((p _).mpr ⟨_,m⟩) ((e _ _ m).mp l)
  | some x =>
    rw [hf] at a
    change Correct (pair t) q ((g x none).map fun b => toLex (x,b))
    have b := k x none
    cases hg : g x none with
    | none =>
      rw [hg] at b
      obtain ⟨y,m⟩ := (p x).mp a.1
      exact (b y m trivial).elim
    | some y =>
      rw [hg] at b
      refine ⟨b.1,(e _ _ b.1).mpr a.2.1,?_⟩
      intro z m l
      have r := a.2.2 _ ((p _).mpr ⟨_,m⟩) ((e _ _ m).mp l)
      apply Prod.Lex.le_iff.mpr
      rcases r.eq_or_lt with r|r
      · exact Or.inr ⟨r,b.2.2 _ (r.symm ▸ (show t (ofLex z).1 (ofLex z).2 from m)) trivial⟩
      exact Or.inl r

theorem advance_spec (q : Option (α ×ₗ β)) :
    Correct (pair t) q (advance f g q) := by
  cases q with
  | none => exact restart_spec p h k none none (fun _ _ _ => Iff.rfl)
  | some z =>
    generalize hz : (ofLex z).1 = a
    generalize hw : (ofLex z).2 = b
    have ez : z = toLex (a,b) := by rw [← hz,← hw]; rfl
    rw [ez,advance]
    simp only [ofLex_toLex]
    have l := k a (some b)
    cases he : g a (some b) with
    | none =>
      rw [he] at l
      apply restart_spec p h k
      intro x y m
      simp only [past,Prod.Lex.lt_iff,ofLex_toLex]
      exact or_iff_left (fun r => l y (r.1.symm ▸ m) r.2)
    | some y =>
      rw [he] at l
      refine ⟨l.1,Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,l.2.1⟩),?_⟩
      intro w m r
      apply Prod.Lex.le_iff.mpr
      rcases Prod.Lex.lt_iff.mp r with r|⟨r,o⟩
      · exact Or.inl r
      change a = (ofLex w).1 at r
      exact Or.inr ⟨r,l.2.2 _ (r.symm ▸ (show t (ofLex w).1 (ofLex w).2 from m)) o⟩
end Cursor

end SmallCover.Draft.Clip
