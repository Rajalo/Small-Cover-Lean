import SmallCover.Draft.SearchCharge

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- One isolated vertex ensures a nonempty universe even on empty input. -/
abbrev Point (N : Set (Finset C)) (d : ℕ) :=
  Option (C ⊕ (↥N ⊕ (↥N × C × Fin (d+1))))
def item (x : C) : Point N d := some (.inl x)
def demand (F : ↥N) : Point N d := some (.inr (.inl F))
def link (F : ↥N) (x : C) (i : Fin (d+1)) : Point N d := some (.inr (.inr (F,x,i)))
def hub (a : Point N d) := (∃ x, a = item x) ∨ ∃ F, a = demand F
def candidate (a : Point N d) := ∃ x, a = item x

inductive Arc (N : Set (Finset C)) (d : ℕ) : Point N d → Point N d → Prop
  | first (F : ↥N) (x : C) (h : x ∈ F.val) : Arc N d (item x) (link F x 0)
  | step (F : ↥N) (x : C) (i j : Fin (d+1)) (h : x ∈ F.val) (e : i.val+1 = j.val) :
      Arc N d (link F x i) (link F x j)
  | last (F : ↥N) (x : C) (h : x ∈ F.val) : Arc N d (link F x (Fin.last d)) (demand F)

def adj {X : Type} (R : X → X → Prop) (a b : X) := R a b ∨ R b a

/-- A walk of length n starting at x, with all vertices before the last in U. -/
inductive Route {X : Type} (R : X → X → Prop) (U : Set X) (x : X) : X → ℕ → Prop
  | nil : Route R U x x 0
  | more {y z : X} {n : ℕ} : Route R U x y n → y ∈ U → adj R y z → Route R U x z (n+1)

/-- Ordinary depth-r topological minor model. Internal vertices are
private. At each endpoint, incident edges depart by different neighbors. -/
structure Model {X : Type} (R : X → X → Prop) (V E : Type) [DecidableEq V] (r : ℕ) where
  branch : V → X
  inj : Function.Injective branch
  src : E → V
  dst : E → V
  distinct : ∀ e, src e ≠ dst e
  simple : Function.Injective (fun e => ({src e,dst e} : Finset V))
  mid : E → Set X
  off : ∀ e v, branch v ∉ mid e
  privateAt : ∀ e f, e ≠ f → Disjoint (mid e) (mid f)
  path : ∀ e, ∃ n ≤ 2*r+1, Route R (insert (branch (src e)) (mid e))
    (branch (src e)) (branch (dst e)) n
  port : V → E → X
  next : ∀ v e, v = src e ∨ v = dst e → adj R (branch v) (port v e)
  unique : ∀ v e f, v = src e ∨ v = dst e → v = src f ∨ v = dst f →
    port v e = port v f → e = f

def scale (a : Point N d) (t : Point N d) : ℕ := if a=t then 0 else d+2
def level (a : Point N d) : Point N d → ℕ
  | some (.inr (.inr (F,x,i))) =>
    if a = item x then i.val+1 else if a = demand F then d+1-i.val else d+2
  | y => scale a y

theorem lipschitz {a y z : Point N d} (g : Arc N d y z) :
    level a y ≤ level a z + 1 ∧ level a z ≤ level a y + 1 := by
  cases g <;> simp only [level,scale,item,demand,link,Fin.val_zero,Fin.val_last] <;>
    split_ifs <;> first | omega | (subst a; simp_all)

theorem separation {a t : Point N d} {U : Set (Point N d)} (h : hub a) (k : hub t)
    (ne : a ≠ t) (p : Route (Arc N d) U a t n) : d+2 ≤ n := by
  have low : level a a = 0 := by
    rcases h with ⟨x,rfl⟩|⟨F,rfl⟩ <;> simp [level,scale,item,demand]
  have high : level a t = d+2 := by
    rcases k with ⟨x,rfl⟩|⟨F,rfl⟩ <;> simp [level,scale,item,demand] at ne ⊢ <;> exact ne
  suffices ∀ {w m}, Route (Arc N d) U a w m → level a w ≤ m from high ▸ this p
  intro w m q
  induction q with
  | nil => exact low.le
  | more _ _ edge ih =>
    exact le_trans (edge.elim (fun v => (lipschitz v).2) (fun v => (lipschitz v).1))
      (Nat.succ_le_succ ih)

end SmallCover.Draft.Logic.Stretch

