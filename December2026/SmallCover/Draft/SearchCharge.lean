import SmallCover.Draft.DistrictSolver
import SmallCover.Draft.PaidMarks

/-! Cost semantics of the exchange trace. A step pays for all tested sentence shapes and every trial pin. No search or witness oracle is charged as a primitive. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Finset Exchange Density Ray
variable {C : Type} [Fintype C] [DecidableEq C] {N : Set (Finset C)} {d b : ℕ}
abbrev DecisionCost (C : Type) (b : ℕ) :=
  (A : Finset C) → (k : Shape b) → Domains (Vars k.1 k.2) C → ℕ
def CallBound (cost : DecisionCost C b) (L : ℕ) := ∀ A k D, cost A k D ≤ L

def shapeWork (cost : DecisionCost C b) (A : Finset C) :=
  ((pairs b).map (fun k => cost A k (fun _ _ => True))).sum
def pinWork (cost : DecisionCost C b) (A : Finset C) (k : Shape b)
    (Q : List (Domains (Vars k.1 k.2) C)) := (Q.map (cost A k)).sum

theorem sum_work {X : Type} (l : List X) (p : X → ℕ) (L : ℕ) (h : ∀ x, p x ≤ L) :
    (l.map p).sum ≤ l.length*L := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm (l.length*_)]
    exact Nat.add_le_add (h i) ih

/-- The polynomial overhead allows writing the full unary tables for each
call, scanning the selection, copying the pins, scanning the relation and
applying the exchange. The input size counts rows and candidate names. -/
def overhead (d b x : ℕ) := bitCharge (x+d+b+16) (128*(x+d+b+1)^5)

inductive CostTrace (m : Checker (database N)) (d b : ℕ)
    (price : DecisionCost C b) (extra : ℕ) : Finset C → Finset C → ℕ → Prop
  | stop {A} (h : findShape m d b A = .none) :
      CostTrace m d b price extra A A (shapeWork price A+(pairs b).length*extra)
  | step {A B u} {k : Shape b} {e : Vars k.1 k.2 → C}
      (h : findShape m d b A = some k) (p : matchesAll (recovered m d A k).1 e)
      (r : CostTrace m d b price extra ((A \ dropSet e) ∪ addSet e) B u) :
      CostTrace m d b price extra A B (shapeWork price A +
        pinWork price A k (recovered m d A k).2 +
        ((pairs b).length+(recovered m d A k).2.length)*extra + u)

theorem search_cost {m : Checker (database N)} {A B : Finset C} {n L : ℕ}
    (h : Search m d b A B n) {price : DecisionCost C b} (bound : CallBound price L) (extra : ℕ) :
    ∃ w, CostTrace m d b price extra A B w ∧ w ≤ n*(L+extra) := by
  have shapes (a) : shapeWork price a ≤ (pairs b).length*L :=
    sum_work _ _ _ (fun k => bound a k _)
  induction h with
  | @stop A h =>
    refine ⟨_,.stop h,?_⟩
    rw [mul_add]
    exact Nat.add_le_add_right (shapes A) _
  | @step A B n k e h p r ih =>
    obtain ⟨w,g,v⟩ := ih
    have u : pinWork price A k (recovered m d A k).2 ≤ (recovered m d A k).2.length*L :=
      sum_work _ _ _ (bound A k)
    refine ⟨_,.step h p g,?_⟩
    rw [add_mul _ n,mul_add (_+_) L extra,add_mul _ _ L]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (shapes A) u) _) v

/-- Specialization of bounded-expansion first-order decision to the query
syntax. The coefficient is allowed to depend on rank and sentence parameters.
The exponent is uniform, even when the vocabulary changes. -/
structure ModelChecking where
  provide : DecisionProvider
  factor : ℕ → ℕ → ℕ
  degree : ℕ
  invoke : ∀ {C : Type} [Fintype C] [DecidableEq C] (N : Set (Finset C))
    (d b : ℕ), rankAtMost N d → Expansion N d → Finset C →
    (k : Shape b) → Domains (Vars k.1 k.2) C → Run Bool
  correct : ∀ {C : Type} [Fintype C] [DecidableEq C] (N : Set (Finset C))
    (d b : ℕ) (r : rankAtMost N d) (exp : Expansion N d) (A) (k : Shape b) (D),
    (invoke N d b r exp A k D).val =
      (provide N d r exp).ask (query d k.1 k.2) A D
  bound : ∀ {C : Type} [Fintype C] [DecidableEq C] (N : Set (Finset C))
    (d b : ℕ) (r : rankAtMost N d) (exp : Expansion N d),
    CallBound (b:=b) (fun A k D => (invoke N d b r exp A k D).work)
      (factor d b*(Fintype.card C+N.ncard+1)^degree)

def ModelChecking.cost (m : ModelChecking) (N : Set (Finset C)) (d b : ℕ)
    (r : rankAtMost N d) (exp : Expansion N d) : DecisionCost C b :=
  fun A k D => (m.invoke N d b r exp A k D).work

end SmallCover.Draft.Logic
