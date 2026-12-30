import SmallCover.Draft.SweepWork

/-! Keep one actual solution per key in the row table. The representative is picked by a list scan, so equal-cost ties need no choice function. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Sweep
set_option maxHeartbeats 2200000

variable {α β : Type} [DecidableEq β]
def uniqueBy (key : α → β) : List α → List α
  | [] => []
  | x :: xs =>
    let ys := uniqueBy key xs
    if key x ∈ ys.map key then ys else x :: ys

theorem keys_nodup (key : α → β) (xs : List α) :
    ((uniqueBy key xs).map key).Nodup := by
  induction xs with
  | nil => simp [uniqueBy]
  | cons x xs ih =>
    rw [uniqueBy]
    split
    · exact ih
    rename_i a
    exact List.nodup_cons.mpr ⟨a,ih⟩

theorem keys_mem (key : α → β) (xs : List α) (v : β) :
    v ∈ (uniqueBy key xs).map key ↔ v ∈ xs.map key := by
  induction xs with
  | nil => simp [uniqueBy]
  | cons x xs ih =>
    simp only [uniqueBy,List.map_cons,List.mem_cons]
    split
    · rename_i h
      exact ⟨fun e => .inr (ih.mp e),by rintro (rfl|m); exact h; exact ih.mpr m⟩
    simp only [List.map_cons,List.mem_cons,ih]

theorem keys_sub (key : α → β) (xs : List α) : uniqueBy key xs ⊆ xs := by
  induction xs with
  | nil => exact fun _ a => a
  | cons x xs ih =>
    simp only [uniqueBy]
    intro y e
    split at e
    · exact List.mem_cons_of_mem _ (ih e)
    rcases List.mem_cons.mp e with rfl|g
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (ih g)

variable {C : Type} [DecidableEq C]
abbrev History (C : Type) := Finset C
def maintain (key : History C → Entry C) (L : List (History C)) :=
  uniqueBy key (L.filter fun A =>
    L.all fun B => decide ((key B).1 = (key A).1 → (key A).2 ≤ (key B).2))

theorem maintain_sub (key : History C → Entry C) (L : List (History C)) :
    maintain key L ⊆ L :=
  fun _ h => (List.mem_filter.mp (keys_sub key _ h)).1

def entries (key : History C → Entry C) (L : List (History C)) := (L.map key).toFinset
theorem maintain_keys (key : History C → Entry C) (L : List (History C)) :
    entries key (maintain key L) = trimCost (entries key L) := by
  ext a
  simp only [entries,maintain,List.mem_toFinset,keys_mem,trimCost,Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨A,g,rfl⟩ := List.mem_map.mp h
    obtain ⟨m,s⟩ := List.mem_filter.mp g
    refine ⟨List.mem_map.mpr ⟨A,m,rfl⟩,?_⟩
    intro b hb
    obtain ⟨B,e,rfl⟩ := List.mem_map.mp hb
    exact of_decide_eq_true (List.all_eq_true.mp s B e)
  rintro ⟨a,h⟩
  obtain ⟨A,m,rfl⟩ := List.mem_map.mp a
  refine List.mem_map.mpr ⟨A,List.mem_filter.mpr ⟨m,List.all_eq_true.mpr ?_⟩,rfl⟩
  intro B b
  exact decide_eq_true (h (key B) (List.mem_map.mpr ⟨B,b,rfl⟩))

theorem maintain_length (key : History C → Entry C) (L : List (History C)) :
    (maintain key L).length = (entries key (maintain key L)).card := by
  rw [entries,maintain,List.toFinset_card_of_nodup (keys_nodup key _),List.length_map]

end SmallCover.Draft.Sweep
