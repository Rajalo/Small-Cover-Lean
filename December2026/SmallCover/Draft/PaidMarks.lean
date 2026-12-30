import SmallCover.Draft.FacetBits

/-! A costed two-test pass. The program scans one boundary record at a time, folds the hit count and emits a single bit. The cost model charges full rows including inactive rows. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Finset
structure Run (α : Type) where
  val : α
  work : ℕ

/-- The scalar model allows a read, write, index step, comparison, Boolean
gate or elementary arithmetic operation on a signed binary word. Rational
operations include normalization. A complete row of the FM kernel creates
at most three entries (two products and a difference each), an activation
bit and a strictness bit. There are 32 scalar slots per row. -/
def execute {m : ℕ} (g : Fin m → Cut) : Run Bool :=
  ⟨test g,feasibleWork (3+m)⟩

def bitCharge (W t : ℕ) := t * (W+1)^3
theorem bitCharge_mono {u v w x : ℕ} (a : u ≤ v) (b : w ≤ x) :
    bitCharge u w ≤ bitCharge v x := by unfold bitCharge; gcongr

variable {n m l : ℕ}
structure Pair (m l : ℕ) where
  box : Fin m → Cut
  line : Fin l → Cut
def Pair.fits (B : ℕ) (p : Pair m l) := ready B p.box ∧ ready B p.line

/-- The extra slots per record cover input, the fixed row templates,
incrementing and testing the two accumulators, and cursor advancement. -/
def combine (p : Pair m l) (r : Run (Bool × ℕ)) : Run (Bool × ℕ) :=
  let a := execute p.box
  let b := execute p.line
  ⟨(a.val || r.val.1, (if b.val then 1 else 0)+r.val.2),r.work + a.work + b.work + 256⟩
def pass (p : Fin n → Pair m l) (ids : List (Fin n)) :=
  ids.foldr (fun i acc => combine (p i) acc) (⟨(false,0),2⟩ : Run (Bool × ℕ))
def answer (p : Fin n → Pair m l) : Run Bool :=
  let r := pass p (List.finRange n)
  ⟨r.val.1 || decide (r.val.2 % 2 = 1),r.work+5⟩

theorem pass_spec (p : Fin n → Pair m l) (ids : List (Fin n)) (d : ids.Nodup) :
    (pass p ids).val.1 = ids.any (fun i => test (p i).box) ∧
    (pass p ids).val.2 = (ids.toFinset.filter (fun i => test (p i).line = true)).card := by
  induction ids with
  | nil => simp [pass]
  | cons i ids ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp d
    obtain ⟨x,y⟩ := ih b
    have f : i ∉ ids.toFinset.filter (fun j => test (p j).line = true) := by simp [a]
    change (test (p i).box || (pass p ids).val.1) = _ ∧
      (if test (p i).line then 1 else 0)+(pass p ids).val.2 = _
    rw [x,y,List.toFinset_cons,Finset.filter_insert]
    cases g : test (p i).line <;> simp [g,Finset.card_insert_of_not_mem f,add_comm]
theorem answer_spec (p : Fin n → Pair m l) :
    (answer p).val = ((List.finRange n).any (fun i => test (p i).box) ||
      decide ((univ.filter (fun i => test (p i).line = true)).card % 2 = 1)) := by
  have e : (List.finRange n).toFinset = univ := by ext; simp
  obtain ⟨a,b⟩ := pass_spec p _ (List.nodup_finRange n)
  simp only [answer,a,b,e]

def markBudget (n : ℕ) := n*530752+7
theorem pass_cost {B : ℕ} (p : Fin n → Pair m l) (h : ∀ i, Pair.fits B (p i))
    (ids : List (Fin n)) :
    (pass p ids).work ≤ ids.length*530752+2 := by
  induction ids with
  | nil => simp [pass]
  | cons i ids ih =>
    change (pass p ids).work + feasibleWork (3+m) + feasibleWork (3+l) + 256 ≤ _
    have a := charge_kernel (h i).1
    have b := charge_kernel (h i).2
    rw [List.length_cons]
    omega

theorem answer_cost {B : ℕ} (p : Fin n → Pair m l) (h : ∀ i, Pair.fits B (p i)) :
    (answer p).work ≤ markBudget n := by
  have e := pass_cost p h (List.finRange n)
  rw [List.length_finRange] at e
  unfold markBudget
  change (pass p (List.finRange n)).work + 5 ≤ _
  omega

end SmallCover.Draft.Ray
