import SmallCover.Draft.IncidenceGraph

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- Exact-length directed paths as a first-order formula. -/
def chain {X : Type} (R : X → X → Prop) (x : X) : ℕ → X → Prop
  | 0, y => y = x
  | k+1, y => ∃ z, chain R x k z ∧ R z y

variable {x y : C} {F : ↥N} {i : Fin (d+1)}
omit [DecidableEq C]
theorem link_back (h : chain (Arc N d) (item y) n (link F x i)) :
    x = y ∧ x ∈ F.val := by
  induction n generalizing i with
  | zero => simp [chain,link,item] at h
  | succ n ih =>
    obtain ⟨z,t,u⟩ := h
    cases u with
    | first _ _ m =>
      refine ⟨?_,m⟩
      cases n with
      | zero => simpa [chain,item] using t
      | succ =>
        obtain ⟨_,_,v⟩ := t
        cases v
    | step _ _ j _ _ _ => exact ih t

theorem link_forward (h : x ∈ F.val) (i : Fin (d+1)) :
    chain (Arc N d) (item x) (i.val+1) (link F x i) := by
  induction i using Fin.induction with
  | zero => exact ⟨_,rfl,.first F x h⟩
  | succ i ih => exact ⟨_,ih,.step F x i.castSucc i.succ h rfl⟩

theorem incident_iff :
    chain (Arc N d) (item x) (d+2) (demand F) ↔ x ∈ F.val := by
  constructor
  · rintro ⟨z,t,u⟩
    cases u with
    | last =>
      obtain ⟨rfl,g⟩ := link_back t
      exact g
  intro h
  exact ⟨_,link_forward h (Fin.last d),.last F x h⟩

variable {s t : ℕ}
structure Labels (X : Type) (s t : ℕ) where
  elem : X → Prop
  row : X → Prop
  chosen : X → Prop
  pin : Vars s t → X → Prop

/-- A fixed first-order sentence scheme. The finite blocks and coordinate
tests are expanded at the indicated parameters, independent of the graph. -/
def sentence {X : Type} (R : X → X → Prop) (P : Labels X s t) (d : ℕ) :=
  ∃ e : Vars s t → X, (∀ i, P.elem (e i) ∧ P.pin i (e i)) ∧
    Function.Injective (e ∘ Sum.inl) ∧ Function.Injective (e ∘ Sum.inr) ∧
    (∀ i, P.chosen (e (.inl i))) ∧ (∀ i, ¬P.chosen (e (.inr i))) ∧
    ∀ w, P.row w → ∃ z, P.elem z ∧ chain R z (d+2) w ∧
      ((∃ i, e (.inr i) = z) ∨ P.chosen z ∧ ¬∃ i, e (.inl i) = z)
def paint (N : Set (Finset C)) (d : ℕ) (A : Finset C) (D : Domains (Vars s t) C) :
    Labels (Point N d) s t where
  elem := candidate
  row w := ∃ F, w = demand F
  chosen z := ∃ x ∈ A, z = item x
  pin i z := ∃ x, D i x ∧ z = item x

theorem inj_item : Function.Injective (item (N:=N) (d:=d)) := by
  intro x y h
  simpa [item] using h

end SmallCover.Draft.Logic.Stretch
