import SmallCover.Draft.OrderedRows

/-! Lemma 36. The first-order test is equivalent to an actual legal move in both directions, for every ordering of the finite witness rows. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Finset Density Exchange
abbrev Vars (s t : ℕ) := Fin s ⊕ Fin t
variable {C : Type} [DecidableEq C] {X : Type} {d s t b : ℕ} {N : Set (Finset C)}

def distinct {k : ℕ} (v : Fin k → X) : Form X :=
  .every fun i => .every fun j => if i = j then .eq (v i) (v j) else .neg (.eq (v i) (v j))

def live {j : ℕ} (i : Fin j) : Form (Vars s t ⊕ Fin j) :=
  .either (.someOf fun k : Fin t => .eq (.inr i) (.inl (.inr k)))
    (.both (.selected (.inr i))
      (.every fun k : Fin s => .neg (.eq (.inr i) (.inl (.inl k)))))

def checks (d s t : ℕ) : Form (Vars s t) :=
  .every fun j : Fin (d+1) => .block j.val
    (.either (.neg (.row j.val Sum.inr)) (.someOf fun i => live i))

def query (d s t : ℕ) : Form (Vars s t) :=
  .both (distinct Sum.inl) (.both (distinct Sum.inr)
    (.both (.every fun i => .selected (.inl i))
      (.both (.every fun i => .neg (.selected (.inr i))) (checks d s t))))

variable (L : Relations C) (A : Finset C)
omit [DecidableEq C] in
theorem distinct_correct (e : X → C) {k : ℕ} (v : Fin k → X) :
    eval L A e (distinct v) ↔ Function.Injective (e ∘ v) := by
  simp only [distinct,eval]
  constructor
  · intro h i j eq
    by_contra ne
    have g := h i j
    rw [if_neg ne] at g
    exact g eq
  · intro f i j
    split
    · rename_i eq; subst i; exact rfl
    · exact fun eq => by rename_i ne; exact ne (f eq)

def dropSet (e : Vars s t → C) := entries (e ∘ Sum.inl)
def addSet (e : Vars s t → C) := entries (e ∘ Sum.inr)
theorem live_correct (e : Vars s t → C) {j : ℕ} (v : Fin j → C) (i : Fin j) :
    eval L A (Sum.elim e v) (live i) ↔
      v i ∈ addSet e ∨ v i ∈ A ∧ v i ∉ dropSet e := by
  simp [live,eval,addSet,dropSet,eq_comm]

theorem checks_correct (rank : rankAtMost N d) (e : Vars s t → C) :
    eval (database N) A e (checks d s t) ↔ accepts N A (dropSet e) (addSet e) := by
  change (∀ j : Fin (d+1), ∀ v : Fin j.val → C,
    ¬ database N j.val v ∨ ∃ i, eval (database N) A (Sum.elim e v) (live i)) ↔ _
  constructor
  · intro h F hf
    obtain ⟨j,hj,v,hv,rfl⟩ := (show F ∈ listed (database N) d by rwa [listed_database rank])
    obtain ⟨i,g⟩ := (h ⟨j,Nat.lt_succ_of_le hj⟩ v).resolve_left (not_not.mpr hv)
    exact ⟨v i,mem_entries.mpr ⟨i,rfl⟩,(live_correct _ _ _ _ _).mp g⟩
  · intro h j v
    by_cases hv : database N j.val v
    · have g : entries v ∈ N := (listed_database rank) ▸
        (show entries v ∈ listed (database N) d from ⟨_,Nat.le_of_lt_succ j.isLt,v,hv,rfl⟩)
      obtain ⟨x,hx,hg⟩ := h _ g
      obtain ⟨i,rfl⟩ := mem_entries.mp hx
      exact .inr ⟨i,(live_correct _ _ _ _ _).mpr hg⟩
    exact .inl hv

theorem query_correct (rank : rankAtMost N d) (e : Vars s t → C) :
    eval (database N) A e (query d s t) ↔
      Function.Injective (e ∘ Sum.inl) ∧ Function.Injective (e ∘ Sum.inr) ∧
      dropSet e ⊆ A ∧ Disjoint (addSet e) A ∧ accepts N A (dropSet e) (addSet e) := by
  rw [query,eval,distinct_correct,eval,distinct_correct,eval,eval,checks_correct _ rank]
  simp only [eval]
  have u : (∀ i, e (Sum.inl i) ∈ A) ↔ dropSet e ⊆ A := by
    constructor
    · intro h x hx
      obtain ⟨i,rfl⟩ := mem_entries.mp hx
      exact h i
    · exact fun h i => h (mem_entries.mpr ⟨i,rfl⟩)
  have v : (∀ i, e (Sum.inr i) ∉ A) ↔ Disjoint (addSet e) A := by
    rw [disjoint_left]
    constructor
    · intro h x hx
      obtain ⟨i,rfl⟩ := mem_entries.mp hx
      exact h i
    · exact fun h i => h (mem_entries.mpr ⟨i,rfl⟩)
  rw [u,v]

theorem query_move (rank : rankAtMost N d) (e : Vars s t → C)
    (hs : s ≤ b) (ht : t < s) (ok : eval (database N) A e (query d s t)) :
    Move N b A ((A \ dropSet e) ∪ addSet e) := by
  obtain ⟨f,g,u,v,h⟩ := (query_correct A rank e).mp ok
  exact ⟨_,_,u,v,by simpa [dropSet,entries_card f] using hs,
    by simpa [dropSet,addSet,entries_card f,entries_card g] using ht,h,rfl⟩

theorem move_query (rank : rankAtMost N d) {B : Finset C} (m : Move N b A B) :
    ∃ s ≤ b, ∃ t < s, ∃ e, eval (database N) A e (query d s t) := by
  obtain ⟨Z,W,hz,hw,hs,ht,h,_⟩ := m
  let e := Sum.elim (orderRow Z) (orderRow W)
  refine ⟨_,hs,_,ht,e,(query_correct A rank e).mpr ⟨order_inj Z,order_inj W,?_⟩⟩
  change entries (orderRow Z) ⊆ A ∧ Disjoint (entries (orderRow W)) A ∧
    accepts N A (entries (orderRow Z)) (entries (orderRow W))
  rwa [entries_order,entries_order, and_iff_right hz, and_iff_right hw]

end SmallCover.Draft.Logic
