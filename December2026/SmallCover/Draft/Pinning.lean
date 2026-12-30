import SmallCover.Draft.ExchangeSentence

/-! Decision-to-search reduction by unary pins. The recursive procedure also returns the list of all domain queries, including unsuccessful trials. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Finset Density Exchange
variable {C X : Type} [Fintype C] [Fintype X] [DecidableEq X]
abbrev Domains (X C : Type) := X → C → Prop
def matchesAll (D : Domains X C) (e : X → C) := ∀ i, D i (e i)
def satisfy (P : (X → C) → Prop) (D : Domains X C) := ∃ e, P e ∧ matchesAll D e
def pin (D : Domains X C) (i : X) (c : C) : Domains X C :=
  fun j x => D j x ∧ (i = j → x = c)
def choosePin (ask : Domains X C → Bool) (D : Domains X C) (i : X) :=
  match (univ : Finset C).toList.find? (fun c => ask (pin D i c)) with
  | some c => pin D i c
  | none => D

def recover (ask : Domains X C → Bool) :
    List X → Domains X C → Domains X C × List (Domains X C)
  | [], D => (D,[])
  | i::l, D =>
    let r := recover ask l (choosePin ask D i)
    (r.1, (univ : Finset C).toList.map (pin D i) ++ r.2)

variable (ask : Domains X C → Bool) (P : (X → C) → Prop)
  (ok : ∀ D, ask D = true ↔ satisfy P D)
omit [Fintype X] [DecidableEq X] in
theorem query_length (l : List X) (D : Domains X C) :
    (recover ask l D).2.length = l.length * Fintype.card C := by
  induction l generalizing D with
  | nil => simp [recover]
  | cons i l ih =>
    simp only [recover,List.length_append,List.length_map,Finset.length_toList,
      card_univ,List.length_cons,ih]
    ring

include ok
omit [Fintype X] [DecidableEq X] in
theorem choose_pin_correct (D : Domains X C) (i : X) (yes : satisfy P D) :
    ∃ c, choosePin ask D i = pin D i c ∧ satisfy P (pin D i c) := by
  unfold choosePin
  split
  · rename_i c h
    have good := List.find?_some h
    exact ⟨c,rfl,(ok _).mp good⟩
  · rename_i h
    obtain ⟨e,g,he⟩ := yes
    have w : satisfy P (pin D i (e i)) := ⟨e,g,fun j => ⟨he j,fun eq => by rw [eq]⟩⟩
    exact ((List.find?_eq_none.mp h (e i) (by simp)) ((ok _).mpr w)).elim

omit [Fintype X] [DecidableEq X] in
theorem pin_invariant (l : List X) (D : Domains X C) (yes : satisfy P D) :
    let E := (recover ask l D).1
    satisfy P E ∧ (∀ j x, E j x → D j x) ∧
      (∀ i ∈ l, ∀ x y, E i x → E i y → x = y) := by
  induction l generalizing D with
  | nil => exact ⟨yes,fun _ _ h => h,by simp⟩
  | cons i l ih =>
    obtain ⟨c,eq,hc⟩ := choose_pin_correct ask P ok D i yes
    obtain ⟨sat,sub,un⟩ := ih (pin D i c) hc
    simp only [recover,eq]
    refine ⟨sat,fun j x h => (sub j x h).1,?_⟩
    intro j hj x y hx hy
    rcases List.mem_cons.mp hj with rfl|mem
    · exact ((sub _ _ hx).2 rfl).trans ((sub _ _ hy).2 rfl).symm
    · exact un _ mem x y hx hy

omit [DecidableEq X] in
theorem pin_search (yes : ask (fun _ _ => True) = true) :
    let r := recover ask univ.toList (fun _ _ => True)
    r.2.length = Fintype.card X * Fintype.card C ∧
    (∃ e, matchesAll r.1 e) ∧ (∀ e, matchesAll r.1 e → P e) ∧
    ∀ e f, matchesAll r.1 e → matchesAll r.1 f → e = f := by
  let D : Domains X C := fun _ _ => True
  let l := (univ : Finset X).toList
  obtain ⟨⟨e,hp,he⟩,_,un⟩ := pin_invariant ask P ok l D ((ok _).mp yes)
  have uniq (x y) (hx : matchesAll (recover ask l D).1 x) (hy : matchesAll (recover ask l D).1 y) :
      x = y := funext fun i => un i (by simp [l]) _ _ (hx i) (hy i)
  exact ⟨by simpa [l] using query_length ask l D,⟨e,he⟩,
    fun f hf => (uniq e f he hf) ▸ hp,uniq⟩

end SmallCover.Draft.Logic
