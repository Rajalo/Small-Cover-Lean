import SmallCover.Draft.Pinning

/-! An exchange solver using only first-order decision queries. Its selection predicates are unary. The oracle has no optimization or witness-finding operation. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Finset Exchange Density
variable {C : Type} [Fintype C] [DecidableEq C] {N : Set (Finset C)}
  {d b : ℕ} {c γ : ℝ}

/-- The decision interface. An allowed domain is a unary relation for each
free variable. The existential closure includes those unary restrictions. -/
structure Checker (L : Relations C) where
  ask : ∀ {X : Type}, Form X → Finset C → Domains X C → Bool
  correct : ∀ {X : Type} (p : Form X) (A : Finset C) (D : Domains X C),
    ask p A D = true ↔ satisfy (fun e => eval L A e p) D

abbrev Shape (b : ℕ) := Fin (b+1) × Fin (b+1)
def pairs (b : ℕ) := (univ : Finset (Shape b)).toList

variable (m : Checker (database N))
def test (m : Checker (database N)) (d : ℕ) (A : Finset C) (k : Shape b) :=
  decide (k.2.val < k.1.val) && m.ask (query d k.1 k.2) A (fun _ _ => True)
def findShape (m : Checker (database N)) (d b : ℕ) (A : Finset C) :=
  (pairs b).find? (test m d A)

omit [Fintype C] in
theorem no_shape (rank : rankAtMost N d) {A : Finset C}
    (none : findShape m d b A = .none) : ¬∃ B, Move N b A B := by
  rintro ⟨B,g⟩
  obtain ⟨s,hs,t,ht,e,he⟩ := move_query _ rank g
  let k : Shape b := (⟨s,by omega⟩,⟨t,by omega⟩)
  apply List.find?_eq_none.mp none k (by simp [pairs])
  rw [test,Bool.and_eq_true,decide_eq_true_eq,m.correct]
  exact ⟨ht,e,he,fun _ => trivial⟩

def queriesPerRound (C : Type) [Fintype C] (b : ℕ) :=
  (b+1)^2 + 2*b*Fintype.card C
def recovered (m : Checker (database N)) (d : ℕ) (A : Finset C) (k : Shape b) :=
  recover (m.ask (query d k.1 k.2) A) univ.toList (fun _ _ => True)

theorem pin_shape (rank : rankAtMost N d) {A : Finset C} {k : Shape b}
    (found : findShape m d b A = some k) :
    let r := recovered m d A k
    (pairs b).length + r.2.length ≤ queriesPerRound C b ∧
    (∃ e, matchesAll r.1 e) ∧
    (∀ e, matchesAll r.1 e → Move N b A ((A \ dropSet e) ∪ addSet e)) ∧
    ∀ e f, matchesAll r.1 e → matchesAll r.1 f → e = f := by
  unfold findShape at found
  have h := List.find?_some found
  rw [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨ct,ex,sol,uq⟩ := pin_search _ _ (m.correct (query d k.1 k.2) A) h.2
  refine ⟨?_,ex,fun e g => query_move A rank e (Nat.le_of_lt_succ k.1.isLt) h.1 (sol e g),uq⟩
  dsimp only [recovered]
  rw [ct]
  simp only [pairs,Shape,Vars,length_toList,card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_sum,queriesPerRound,pow_two]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

inductive Search (m : Checker (database N)) (d b : ℕ) : Finset C → Finset C → ℕ → Prop
  | stop {A} (h : findShape m d b A = .none) : Search m d b A A (pairs b).length
  | step {A B n} {k : Shape b} {e : Vars k.1 k.2 → C}
      (h : findShape m d b A = some k) (p : matchesAll (recovered m d A k).1 e)
      (r : Search m d b ((A \ dropSet e) ∪ addSet e) B n) :
      Search m d b A B ((pairs b).length + (recovered m d A k).2.length + n)

theorem fo_search (rank : rankAtMost N d) (moves : ExchangeBound N c)
    (hp : 0 < γ) (hu : γ ≤ 1) (A : Finset C) (ha : feasible N A) :
    ∃ B n, Search m d ⌈c/γ^2⌉₊ A B n ∧ feasible N B ∧
      (∀ U : Finset C, feasible N U → (B.card:ℝ) ≤ (1+γ)*U.card) ∧
      n ≤ (A.card+1)*queriesPerRound C ⌈c/γ^2⌉₊ := by
  let t := ⌈c/γ^2⌉₊
  induction A using WellFounded.induction (measure (fun S : Finset C => S.card)).wf with
  | h A ih =>
    cases found : findShape m d t A with
    | none =>
      refine ⟨A,_,.stop found,ha,?_,?_⟩
      · intro U g
        exact le_of_not_gt fun h => no_shape m rank found (moves γ hp hu A U ha g h)
      · have l : (pairs t).length = (t+1)^2 := by simp [pairs,Shape,pow_two]
        rw [l]
        exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
    | some k =>
      obtain ⟨ct,⟨e,g⟩,sol,_⟩ := pin_shape m rank found
      obtain ⟨ok,lt⟩ := improves (sol e g)
      obtain ⟨B,n,path,fb,approx,len⟩ := ih _ lt ok
      refine ⟨B,_,.step found g path,fb,approx,?_⟩
      apply (Nat.add_le_add ct len).trans
      rw [add_comm,← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ lt)

end SmallCover.Draft.Logic
