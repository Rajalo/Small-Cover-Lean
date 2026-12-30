import SmallCover.Imports
import Mathlib.Data.Fintype.Pi

/-! Section 7. Finite witnesses, exchanges and pricing repeated records. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
variable {X C : Type*} [Fintype C] [DecidableEq C]

def sigOf (hit : C → X → Prop) (x : X) := Finset.univ.filter fun c => hit c x
def feasible (needs : Set (Finset C)) (S : Finset C) :=
  ∀ W ∈ needs, ∃ c ∈ W, c ∈ S

omit [DecidableEq C] in
theorem witnesses (hit : C → X → Prop) (P : Set X) :
    (sigOf hit '' P).Finite ∧ ∀ A : Finset C, feasible (sigOf hit '' P) A ↔
      ∀ x ∈ P, ∃ i ∈ A, hit i x := by
  refine ⟨Set.toFinite _,?_⟩
  intro A
  constructor
  · intro h x hx
    obtain ⟨i,hi,ha⟩ := h _ (Set.mem_image_of_mem _ hx)
    exact ⟨i,ha,(Finset.mem_filter.mp hi).2⟩
  · rintro h _ ⟨x,hx,rfl⟩
    obtain ⟨i,ha,hi⟩ := h x hx
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,ha⟩

def accepts (needs : Set (Finset C)) (A Z W : Finset C) :=
  ∀ F ∈ needs, ∃ v ∈ F, v ∈ W ∨ v ∈ A ∧ v ∉ Z

omit [Fintype C] in
theorem formula (needs : Set (Finset C)) (A Z W : Finset C) :
    accepts needs A Z W ↔ feasible needs ((A \ Z) ∪ W) := by
  simp only [accepts,feasible, Finset.mem_union,Finset.mem_sdiff,or_comm]

def Move (N : Set (Finset C)) (b : ℕ) (A B : Finset C) :=
  ∃ Z W : Finset C, Z ⊆ A ∧ Disjoint W A ∧ Z.card ≤ b ∧ W.card < Z.card ∧
    accepts N A Z W ∧ B = (A \ Z) ∪ W

variable {N : Set (Finset C)} {b : ℕ} {A B : Finset C}

omit [Fintype C] in
theorem improves (h : Move N b A B) : feasible N B ∧ B.card < A.card := by
  obtain ⟨Z,W,hz,_,_,hlt,hf,rfl⟩ := h
  refine ⟨(formula _ _ _ _).mp hf,?_⟩
  have h := Finset.card_union_le (A \ Z) W
  rw [Finset.card_sdiff hz] at h
  have := Finset.card_le_card hz
  omega

inductive Path (N : Set (Finset C)) (b : ℕ) : Finset C → Finset C → ℕ → Prop
  | nil (A) : Path N b A A 0
  | cons {A B T n} : Move N b A B → Path N b B T n → Path N b A T (n+1)

omit [Fintype C] in
theorem path_length {n : ℕ} (h : Path N b A B n) : B.card + n ≤ A.card := by
  induction h with
  | nil => simp
  | cons move _ ih => have := (improves move).2; omega

omit [Fintype C] in
theorem terminate (b : ℕ) (h : feasible N A) :
    ∃ T n, Path N b A T n ∧ feasible N T ∧ ¬ ∃ B, Move N b T B := by
  induction A using WellFounded.induction (measure (fun S : Finset C => S.card)).wf with
  | h A ih =>
    by_cases hstep : ∃ B, Move N b A B
    · obtain ⟨B,hB⟩ := hstep
      obtain ⟨hb,hlt⟩ := improves hB
      obtain ⟨T,n,hp,ht,hn⟩ := ih B hlt hb
      exact ⟨T,n+1,.cons hB hp,ht,hn⟩
    exact ⟨A,0,.nil _,h,hstep⟩

/-- Explicit dependency on the geometric exchange lemma. No FO
model-checking or planar separator theorem is presumed by the kernel. -/
theorem approximate (h : feasible N A) (γ : ℝ) (b : ℕ)
    (locality : ∀ S, feasible N S → (1+γ)*A.card < (S.card : ℝ) → ∃ B, Move N b S B) :
    ∃ T n, Path N b Finset.univ T n ∧ n ≤ Fintype.card C ∧ feasible N T ∧
      (T.card : ℝ) ≤ (1+γ)*A.card := by
  have hall : feasible N Finset.univ := by
    intro F hF
    obtain ⟨i,hi,_⟩ := h F hF
    exact ⟨i,hi,Finset.mem_univ _⟩
  obtain ⟨T,n,hp,ht,hn⟩ := terminate b hall
  have hh := path_length hp
  rw [Finset.card_univ] at hh
  exact ⟨T,n,hp,by omega,ht,le_of_not_gt fun g => hn (locality T ht g)⟩

/- Transfer one representative's choices along an incidence bijection. -/
omit [Fintype C] [DecidableEq C] in
theorem transport {D : Type*} (e : C ≃ D) (M : Set (Finset D))
    (h : feasible N A) (matchRows : ∀ R ∈ M, ∃ F ∈ N, F.map e.toEmbedding = R) :
    feasible M (A.map e.toEmbedding) ∧ (A.map e.toEmbedding).card = A.card := by
  refine ⟨?_,Finset.card_map _⟩
  intro R hr
  obtain ⟨F,hf,rfl⟩ := matchRows R hr
  obtain ⟨v,hv,ha⟩ := h F hf
  exact ⟨e v,Finset.mem_map.mpr ⟨v,hv,rfl⟩,Finset.mem_map.mpr ⟨v,ha,rfl⟩⟩

theorem reuse {I R : Type*} [Fintype I] [Fintype R] [DecidableEq R]
    (key : I → R) (price : R → ℕ) :
    (∑ i, price (key i)) = ∑ r, (Finset.univ.filter fun i => key i = r).card * price r := by
  rw [← Finset.sum_fiberwise Finset.univ key (fun i => price (key i))]
  refine Finset.sum_congr rfl fun r _ => ?_
  calc
    _ = ∑ _i ∈ Finset.univ.filter (fun i => key i = r), price r :=
      Finset.sum_congr rfl fun _ hi => congrArg price (Finset.mem_filter.mp hi).2
    _ = _ := by simp
end SmallCover.Draft.Exchange
