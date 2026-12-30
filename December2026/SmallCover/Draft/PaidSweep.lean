import SmallCover.Draft.SweepEngine

/-! Row recursion with explicit work charges. Every attempted transition, even a rejected one, is included. Both quadratic scans for cost dominance and tie removal are included. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Finset Sweep Ray
variable {N q : ℕ} {P : Set Plane} {f : Bits}

def blockCost (N q : ℕ) := 512 * (N+q+1)^8
def calls (t b a : ℕ) := 1+t+b+t*b+a+2*a*a
def row (f : Bits) (j : ℕ) (L : List (Selection N q)) : Run (List (Selection N q)) :=
  let R := candidates f j L
  ⟨maintain (state (j+1)) R,
    calls L.length (options N q j).length R.length * blockCost N q⟩

def engine (f : Bits) (N q : ℕ) : ℕ → Run (List (Selection N q))
  | 0 => ⟨[∅],1⟩
  | j+1 =>
    let prev := engine f N q j
    let now := row f j prev.val
    ⟨now.val,prev.work+now.work⟩

theorem engine_spec (h : correctBits f P) (N q j : ℕ) :
    (∀ A ∈ (engine f N q j).val, historyOK P j A) ∧
    entries (state j) (engine f N q j).val = table (grid P N q) j := by
  induction j with
  | zero =>
    constructor
    · simp [engine,historyOK,covers]
    simp [engine,table,entries,state]
  | succ j ih => exact nextRow_spec h ih.1 ih.2

def sizeBound (N q : ℕ) := 2^((N+q)*(q+1))
theorem lists_bound (h : correctBits f P) (N q j : ℕ) :
    (engine f N q j).val.length ≤ sizeBound N q := by
  have a := (engine_spec h N q j).2
  have b := state_bound P N q j
  have e : (engine f N q j).val.length = (entries (state j) (engine f N q j).val).card := by
    cases j with
    | zero => simp [engine,entries]
    | succ j => exact maintain_length _ _
  rw [e,a]
  exact b

theorem candidates_size (f : Bits) (j : ℕ) (L : List (Selection N q)) :
    (candidates f j L).length ≤ L.length * (options N q j).length := by
  induction L with
  | nil => simp [candidates]
  | cons a as ih =>
    change (trials f j a ++ candidates f j as).length ≤ _
    rw [List.length_append,List.length_cons,add_mul,one_mul,add_comm (as.length*_)]
    apply Nat.add_le_add _ ih
    rw [trials,List.length_map]
    exact List.length_filter_le _ _

theorem calls_bound {t b a S : ℕ} (h : t ≤ S) (u : b ≤ S) (r : a ≤ t*b) (p : 1 ≤ S) :
    calls t b a ≤ 7*S^4 := by
  have d := Nat.mul_le_mul h u
  have e := r.trans d
  have m : S ≤ S*S := Nat.le_mul_of_pos_right S p
  have w : S*S ≤ S^4 := by rw [← sq]; exact Nat.pow_le_pow_right p (by decide)
  have k : a*a ≤ S^4 := (Nat.mul_le_mul e e).trans (by ring_nf; exact le_rfl)
  unfold calls
  rw [mul_assoc 2]
  omega

def rowBudget (N q : ℕ) := 7*sizeBound N q ^ 4 * blockCost N q
theorem engine_cost (h : correctBits f P) (N q j : ℕ) :
    (engine f N q j).work ≤ 1+j*rowBudget N q := by
  induction j with
  | zero => simp [engine]
  | succ j ih =>
    rw [Nat.succ_mul,← add_assoc]
    apply Nat.add_le_add ih
    exact Nat.mul_le_mul_right _ (calls_bound (lists_bound h N q j) (option_count N q j)
      (candidates_size f j _) (Nat.one_le_pow _ _ (by decide)))

def solve (f : Bits) (N q : ℕ) : Run (Selection N q) :=
  let t := engine f N q N
  ⟨(t.val.argmin Finset.card).getD ∅,t.work+(t.val.length+1)*blockCost N q⟩
def sweepBudget (N q : ℕ) :=
  1+N*rowBudget N q+(sizeBound N q+1)*blockCost N q

theorem solve_cost (h : correctBits f P) (N q : ℕ) :
    (solve f N q).work ≤ sweepBudget N q :=
  Nat.add_le_add (engine_cost h N q N)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (lists_bound h N q N) 1))

end SmallCover.Draft.Planar
