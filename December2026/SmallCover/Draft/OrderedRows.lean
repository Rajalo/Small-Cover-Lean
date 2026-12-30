import SmallCover.Draft.DistrictSupport

/-! A finite relational structure with one ordered tuple per incident set. All orderings give the same co-occurrences. Unary predicates for selections and variable domains never introduce graph edges. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Finset Density Exchange
variable {C : Type} [DecidableEq C] {d : ℕ} {N : Set (Finset C)}
def entries {I : Type} [Fintype I] (f : I → C) := univ.image f
@[simp] theorem mem_entries {I : Type} [Fintype I] {f : I → C} {x : C} :
    x ∈ entries f ↔ ∃ i, f i = x := by simp [entries]
theorem entries_card {I : Type} [Fintype I] {f : I → C} (h : Function.Injective f) :
    (entries f).card = Fintype.card I := by rw [entries,card_image_of_injective _ h,card_univ]

def orderRow (S : Finset C) (i : Fin S.card) : C :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).val
omit [DecidableEq C] in
theorem order_inj (S : Finset C) : Function.Injective (orderRow S) :=
  Subtype.val_injective.comp (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.injective
theorem entries_order (S : Finset C) : entries (orderRow S) = S := by
  ext x
  rw [mem_entries]
  constructor
  · rintro ⟨i,rfl⟩
    exact (show orderRow S i ∈ S from Subtype.property _)
  · intro h
    obtain ⟨i,e⟩ := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm.surjective ⟨x,h⟩
    exact ⟨i,congrArg Subtype.val e⟩

abbrev Relations (C : Type) := ∀ j : ℕ, (Fin j → C) → Prop
def database (N : Set (Finset C)) : Relations C :=
  fun j v => ∃ F ∈ N, (⟨j,v⟩ : Σ n : ℕ, Fin n → C) = ⟨F.card,orderRow F⟩
def listed (L : Relations C) (d : ℕ) : Set (Finset C) :=
  {S | ∃ j ≤ d, ∃ v, L j v ∧ entries v = S}

theorem listed_database (rank : rankAtMost N d) : listed (database N) d = N := by
  ext S
  constructor
  · rintro ⟨j,_,v,⟨F,hF,e⟩,rfl⟩
    cases e
    rw [entries_order]
    exact hF
  · intro h
    exact ⟨S.card,rank _ h,orderRow S,⟨S,h,rfl⟩,entries_order _⟩

def adjacent (L : Relations C) (d : ℕ) (x y : C) :=
  x ≠ y ∧ ∃ j ≤ d, ∃ v, L j v ∧ (∃ i, v i = x) ∧ (∃ i, v i = y)
theorem gaifman (rank : rankAtMost N d) (x y : C) :
    adjacent (database N) d x y ↔ x ≠ y ∧ ∃ F ∈ N, x ∈ F ∧ y ∈ F := by
  conv_rhs => rw [← listed_database rank]
  constructor
  · rintro ⟨ne,j,h,v,g,a,b⟩
    exact ⟨ne,_,⟨j,h,v,g,rfl⟩,mem_entries.mpr a,mem_entries.mpr b⟩
  · rintro ⟨ne,_,⟨j,h,v,g,rfl⟩,a,b⟩
    exact ⟨ne,j,h,v,g,mem_entries.mp a,mem_entries.mp b⟩

/-- First-order syntax with finite conjunctions, disjunctions and blocks of bound variables.
The formula contains no elements of the structure. -/
inductive Form : Type → Type 1
  | eq {X} (x y : X) : Form X
  | selected {X} (x : X) : Form X
  | row {X} (j : ℕ) (v : Fin j → X) : Form X
  | neg {X} (p : Form X) : Form X
  | both {X} (p q : Form X) : Form X
  | either {X} (p q : Form X) : Form X
  | every {X} {n : ℕ} (p : Fin n → Form X) : Form X
  | someOf {X} {n : ℕ} (p : Fin n → Form X) : Form X
  | block {X} (j : ℕ) (p : Form (X ⊕ Fin j)) : Form X

def eval (L : Relations C) (A : Finset C) {X : Type} (env : X → C) : Form X → Prop
  | .eq i j => env i = env j
  | .selected i => env i ∈ A
  | .row j v => L j (env ∘ v)
  | .neg p => ¬ eval L A env p
  | .both p q => eval L A env p ∧ eval L A env q
  | .either p q => eval L A env p ∨ eval L A env q
  | .every p => ∀ i, eval L A env (p i)
  | .someOf p => ∃ i, eval L A env (p i)
  | .block j p => ∀ g : Fin j → C, eval L A (Sum.elim env g) p

end SmallCover.Draft.Logic
