import SmallCover.Draft.FrameMesh
import SmallCover.Draft.ReadPieces

/-! Realizing the tester and the two short main-loop segments that
include the south and west boundary tiles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1400000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

variable {a b : ℤ} {ok : ℤ → ℤ → Prop}

def compatibleTest (P : Policy m B) (a b : ℤ) (ok : ℤ → ℤ → Prop) :=
  ∀ ⦃x y⦄, P.accepts x y → ∃ p q, (1 ≤ p ∧ p ≤ m) ∧ (1 ≤ q ∧ q ≤ m) ∧
    tinted x y a b m p q ∧ ok p q

theorem compatibleTest.tint (h : compatibleTest P a b ok) : wellTinted P a b := by
  intro x y g
  obtain ⟨p,q,hp,hq,f,_⟩ := h g
  exact ⟨p,q,hp,hq,f⟩

theorem tester_member (pat : Patch B a b) (s : Bank) : testerBlock a b s ∈ B := by
  cases s
  · exact pat.on 4 3 (by decide)
  · exact pat.on 5 3 (by decide)
  · exact pat.on 4 4 (by decide)
  · exact pat.on 5 4 (by decide)

theorem glued_core (m a b : ℤ) (ok : ℤ → ℤ → Prop) (s : Bank) :
    core m (testerBlock a b s) ∈ glued m a b ok := .inr (mem_iUnion.mpr ⟨s,.inl rfl⟩)

theorem glued_net (pat : Patch B a b) (test : compatibleTest P a b ok) :
    Net P (glued m a b ok) := by
  refine ⟨(glued_connected P.big a b ok).1,?_⟩
  intro x y h
  obtain ⟨p,q,hp,hq,f,g⟩ := test h
  rw [glued_split a b hp hq g]
  intro e he
  obtain ⟨s,hs⟩ := mem_iUnion.mp he
  exact ⟨_,tester_member pat s,_,subset_iUnion _ s,hs,share_fits P.big hp hq pat (P.bound h) f ok s⟩

theorem glued_houses (hm : 4 ≤ m) (a b : ℤ) (ok : ℤ → ℤ → Prop) :
    houses (glued m a b ok) (demands m a b ok) := by
  intro z hz p hp
  exact (glued_connected hm a b ok).2 (mem_iUnion₂.mpr ⟨tile z,⟨z,hz,rfl⟩,hp⟩)

theorem shortX (pat : Patch B a b) (color : wellTinted P a b) :
    Net P (alongX m b (a+7) (a+9)) := by
  have slot : H B b (a+7) (a+9) := by
    intro w l r
    rcases (show w = a+7 ∨ w = a+8 ∨ w = a+9 by omega) with h|h|h <;> subst w
    · simpa only [add_zero] using pat.on 7 0 (by decide)
    · simpa only [add_zero] using pat.on 8 0 (by decide)
    · simpa only [add_zero] using pat.on 9 0 (by decide)
  apply alongX_net (by omega) slot
  intro x y h
  obtain ⟨p,q,_,_,f⟩ := color h
  have eq (w : ℤ) (l : a+7 ≤ w) (r : w ≤ a+9) : x (w,b) = p := by
    rcases (show w = a+7 ∨ w = a+8 ∨ w = a+9 by omega) with hw|hw|hw <;> subst w
    · simpa only [add_zero] using (show x (a+7,b+0) = p from (f 7 0 (by decide)).1)
    · simpa only [add_zero] using (show x (a+8,b+0) = p from (f 8 0 (by decide)).1)
    · simpa only [add_zero] using (show x (a+9,b+0) = p from (f 9 0 (by decide)).1)
  apply (horizontal P.big (P.bound h) slot).mpr
  intro i j hl hij hr
  rw [eq i hl (by omega),eq j (by omega) hr]

theorem shortY (pat : Patch B a b) (color : wellTinted P a b) :
    Net P (alongY m a (b+7) (b+9)) := by
  have slot : V B a (b+7) (b+9) := by
    intro w l r
    rcases (show w = b+7 ∨ w = b+8 ∨ w = b+9 by omega) with h|h|h <;> subst w
    · simpa only [add_zero] using pat.on 0 7 (by decide)
    · simpa only [add_zero] using pat.on 0 8 (by decide)
    · simpa only [add_zero] using pat.on 0 9 (by decide)
  apply alongY_net (by omega) slot
  intro x y h
  obtain ⟨p,q,_,_,f⟩ := color h
  have eq (w : ℤ) (l : b+7 ≤ w) (r : w ≤ b+9) : y (a,w) = q := by
    rcases (show w = b+7 ∨ w = b+8 ∨ w = b+9 by omega) with hw|hw|hw <;> subst w
    · simpa only [add_zero] using (show y (a+0,b+7) = q from (f 0 7 (by decide)).2)
    · simpa only [add_zero] using (show y (a+0,b+8) = q from (f 0 8 (by decide)).2)
    · simpa only [add_zero] using (show y (a+0,b+9) = q from (f 0 9 (by decide)).2)
  apply (vertical P.big (P.bound h) slot).mpr
  intro i j hl hij hr
  rw [eq i hl (by omega),eq j (by omega) hr]


end SmallCover.Draft.Mesh
