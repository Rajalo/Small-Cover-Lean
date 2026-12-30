import SmallCover.Draft.RimCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {u v w : Addr} {g : ℤ → ℤ → Bool}

/-! Each emitted side has material on its left. A prohibited diagonal
pair is the only pattern that could give a vertex two successors. -/

def normal (g : ℤ → ℤ → Bool) :=
  ∀ i j, g i j = g (i-1) (j-1) → g (i-1) j = g i (j-1) → g i j = g (i-1) j

theorem cross_fill {y z : ℤ} (sep : noOpposite (entries F))
    (a : filled F i y = true) (b : filled F (i-1) z = true) :
    filled F (i-1) y = true ∨ filled F i z = true := by
  obtain ⟨e,he,l,r,h⟩ := filled_iff.mp a
  obtain ⟨f,hf,u,v,w⟩ := filled_iff.mp b
  have t := (sep e he f hf).1
  by_cases d : e.1.1 < i
  · exact Or.inl (filled_iff.mpr ⟨e,he,by omega,by omega,h⟩)
  exact Or.inr (filled_iff.mpr ⟨f,hf,by omega,by omega,w⟩)

theorem no_branch (sep : noOpposite (entries F)) : normal (filled F) := by
  intro x y a b
  by_cases h : filled F x y = true
  · rcases cross_fill sep h (a ▸ h : filled F (x-1) (y-1) = true) with u|u
    · exact h.trans u.symm
    · exact h.trans (b.trans u).symm
  cases c : filled F (x-1) y
  · exact Bool.eq_false_iff.mpr h
  rcases cross_fill sep (b.symm.trans c) c with u|u
  · exact (h (a.trans u)).elim
  · exact (h u).elim

def reverse (g : ℤ → ℤ → Bool) (x y : ℤ) := !(g x y)

theorem normal.reverseOk (a : normal g) : normal (reverse g) := by
  simpa [normal,reverse] using a

def moves (u : Addr) (a b c d : Bool) : List Addr :=
  (if a && !d then [(u.1+1,u.2)] else []) ++
  (if b && !a then [(u.1,u.2+1)] else []) ++
  (if c && !b then [(u.1-1,u.2)] else []) ++
  (if d && !c then [(u.1,u.2-1)] else [])

def links (g : ℤ → ℤ → Bool) (u : Addr) :=
  moves u (g u.1 u.2) (g (u.1-1) u.2) (g (u.1-1) (u.2-1)) (g u.1 (u.2-1))

def arc (g : ℤ → ℤ → Bool) (u v : Addr) := v ∈ links g u

theorem choices (a b c d : Bool) (h : a = c → b = d → a = b) :
    (moves u a b c d).length ≤ 1 ∧
    (moves u a b c d = [] ↔ a = b ∧ b = c ∧ c = d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [moves]

theorem one (ng : normal g) (u : Addr) : (links g u).length ≤ 1 :=
  (choices _ _ _ _ (ng u.1 u.2)).1

theorem desert (ng : normal g) (u : Addr) :
    links g u = [] ↔ g u.1 u.2 = g (u.1-1) u.2 ∧
    g (u.1-1) u.2 = g (u.1-1) (u.2-1) ∧ g (u.1-1) (u.2-1) = g u.1 (u.2-1) :=
  (choices _ _ _ _ (ng u.1 u.2)).2

theorem unique (ng : normal g) (x : arc g u v) (y : arc g u w) : v = w := by
  have le := one ng u
  unfold arc at x y
  cases h : links g u with
  | nil => simp [h] at x
  | cons a L =>
    rw [h,List.length_cons] at le
    have e : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [h,e] at x y
    exact x.trans y.symm

theorem steps : arc g u v ↔
    (g u.1 u.2 = true ∧ g u.1 (u.2-1) = false ∧ v = (u.1+1,u.2)) ∨
    (g (u.1-1) u.2 = true ∧ g u.1 u.2 = false ∧ v = (u.1,u.2+1)) ∨
    (g (u.1-1) (u.2-1) = true ∧ g (u.1-1) u.2 = false ∧ v = (u.1-1,u.2)) ∨
    (g u.1 (u.2-1) = true ∧ g (u.1-1) (u.2-1) = false ∧ v = (u.1,u.2-1)) := by
  simp [arc,links,moves,List.mem_ite_nil_right,and_assoc,or_assoc]

theorem flip (h : arc g u v) : arc (reverse g) v u := by
  rcases steps.mp h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩ <;>
    simp [steps,reverse,a,b]

theorem reverse_arc : arc (reverse g) v u ↔ arc g u v := by
  refine ⟨fun h => ?_,flip⟩
  have e : reverse (reverse g) = g := by funext x y; simp [reverse]
  rw [← e]
  exact flip h

theorem active (ng : normal g) (u : Addr) : links (reverse g) u = [] ↔ links g u = [] := by
  simp [desert ng.reverseOk,desert ng,reverse]

theorem target (ng : normal g) (h : arc g u v) : links g v ≠ [] := by
  intro z
  have a := flip h
  unfold arc at a
  simp [(active ng v).mpr z] at a

theorem source (h : arc g u v) : links g u ≠ [] := by
  intro bad
  unfold arc at h
  simp [bad] at h

end SmallCover.Draft.Mesh.Rim
