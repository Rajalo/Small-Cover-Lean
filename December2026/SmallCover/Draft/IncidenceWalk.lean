import SmallCover.Draft.IncidenceGraph

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- Vertices reachable within n hyperedges, staying in a prescribed region. -/
inductive Grow (N : Set (Finset C)) (X : C → Prop) (x : C) : C → ℕ → Prop
  | start : X x → Grow N X x x 0
  | more {y z : C} {F : Finset C} {m : ℕ} : Grow N X x y m →
      X z → F ∈ N → y ∈ F → z ∈ F → Grow N X x z (m+1)

variable {X : C → Prop} {x y : C} {m : ℕ}

omit [DecidableEq C] in
theorem Grow.end_mem (h : Grow N X x y n) : X y := by
  cases h with
  | start v => exact v
  | more _ v => exact v

section
variable [Fintype C]
def ball (N : Set (Finset C)) (X : C → Prop) (x : C) (r : ℕ) :=
  univ.filter fun y => ∃ n ≤ r, Grow N X x y n
omit [DecidableEq C] in
theorem ball_iff : y ∈ ball N X x r ↔ ∃ n ≤ r, Grow N X x y n := by simp [ball]
omit [DecidableEq C] in
theorem inside (h : y ∈ ball N X x r) : X y := by
  obtain ⟨_,_,a⟩ := ball_iff.mp h
  exact a.end_mem

theorem radius (h : X x) : radiusAtMost N (ball N X x r) x r := by
  refine ⟨ball_iff.mpr ⟨0,Nat.zero_le _,.start h⟩,?_⟩
  intro y l
  obtain ⟨n,b,g⟩ := ball_iff.mp l
  refine ⟨_,b,?_⟩
  clear l
  induction g with
  | start a => exact ⟨_,.nil _ (ball_iff.mpr ⟨_,b,.start a⟩)⟩
  | more a z f u v ih =>
    obtain ⟨W,w⟩ := ih (by omega)
    exact ⟨_,w.more (ball_iff.mpr ⟨_,b,.more a z f u v⟩) f u v⟩
end

def seen (N : Set (Finset C)) (X : C → Prop) (x : C) (n : ℕ) (F : ↥N) :=
  ∃ y ∈ F.val, ∃ m ≤ n, Grow N X x y m
def state (N : Set (Finset C)) (X : C → Prop) (x : C) (n : ℕ) : Point N d → Prop
  | some (.inl y) => y = x ∨ ∃ F : ↥N, y ∈ F.val ∧ ∃ m < n, seen N X x m F
  | some (.inr (.inl F)) => seen N X x n F
  | some (.inr (.inr (F,_,_))) => seen N X x n F
  | none => False
omit [DecidableEq C] in
theorem later {F : ↥N} (h : seen N X x n F) : seen N X x (n+1) F := by
  obtain ⟨a,b,m,k,u⟩ := h
  exact ⟨a,b,m,by omega,u⟩

omit [DecidableEq C] in
theorem arrive (u : X x) (v : X y) (s : state N X x n (item (d:=d) y)) :
    ∃ m ≤ n, Grow N X x y m := by
  change y=x ∨ _ at s
  rcases s with e|⟨F,b,m,t,z,a,k,w,g⟩
  · subst y;exact ⟨0,by omega,.start u⟩
  exact ⟨k+1,by omega,.more g v F.property a b⟩

omit [DecidableEq C] in
theorem track {U : Set (Point N d)} {t : Point N d} (u : X x)
    (sub : ∀ z, item z ∈ U → X z) (p : Route (Arc N d) U (item x) t n) :
    state N X x n t := by
  induction p with
  | nil => exact Or.inl rfl
  | @more y z n _ mem e ih =>
    rcases e with a|a
    · cases a with
      | first F y h =>
        obtain ⟨k,b,w⟩ := arrive u (sub y mem) ih
        exact ⟨y,h,k,by omega,w⟩
      | step => exact later ih
      | last => exact later ih
    cases a with
    | first F y h => exact Or.inr ⟨F,h,n,by omega,ih⟩
    | step => exact later ih
    | last => exact later ih

omit [DecidableEq C] in
theorem projected [Fintype C] {U : Set (Point N d)} (u : X x)
    (sub : ∀ z, item z ∈ U → X z) (p : Route (Arc N d) U (item x) (item y) n)
    (t : n ≤ r) (ne : x ≠ y) :
    ∃ z ∈ ball N X x r, ∃ F ∈ N, z ∈ F ∧ y ∈ F := by
  have s := track u sub p
  change y=x ∨ _ at s
  obtain ⟨F,b,m,j,z,a,k,w,g⟩ := s.resolve_left ne.symm
  exact ⟨z,ball_iff.mpr ⟨k,by omega,g⟩,_,F.property,a,b⟩

end SmallCover.Draft.Logic.Stretch

