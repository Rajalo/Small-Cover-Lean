import SmallCover.Draft.GridShift

/-! Rational input conversion, including edges and vertices as triples with repetitions. Each triple has an explicit finite integer expression tree for its contribution to the shift. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

abbrev Triple := Fin 3 → Fin 3 → ℚ
def den (p : Triple) (i : Fin 3) := rationalHomogeneous (p i) 3
def num (p : Triple) (i j : Fin 3) := rationalHomogeneous (p i) j.castSucc
def tripleFrame (p : Triple) : Frame where
  h := den p 0 * den p 1 * den p 2
  base := fun j => num p 0 j * den p 1 * den p 2
  a := fun j => num p 1 j * den p 0 * den p 2 - num p 0 j * den p 1 * den p 2
  b := fun j => num p 2 j * den p 0 * den p 1 - num p 0 j * den p 1 * den p 2
  pos := mul_pos (mul_pos (rationalHomogeneous_pos _) (rationalHomogeneous_pos _))
    (rationalHomogeneous_pos _)

theorem triple_equation (p : Triple) (j : Fin 3) (u v : ℝ) :
    let F := tripleFrame p
    (F.h:ℝ)*((p 0 j:ℝ)+u*((p 1 j:ℝ)-p 0 j)+v*((p 2 j:ℝ)-p 0 j)) =
      F.base j + u*F.a j + v*F.b j := by
  have coord (i : Fin 3) : (num p i j:ℝ) = den p i * (p i j:ℝ) := by
    exact_mod_cast rationalHomogeneous_coordinate (p i) j
  simp only [tripleFrame,Int.cast_mul,Int.cast_sub,coord]
  ring

def meshRadix {I : Type} [Fintype I] (P : I → Triple) := radix (tripleFrame ∘ P)

theorem rational_mesh_shift {I : Type} [Fintype I] (P : I → Triple) (k : I)
    (S : Set (Fin 3)) (z : Vec) (u v : ℝ)
    (meet : ∀ j ∈ S, (z j:ℝ)+shift3 (meshRadix P) j =
      (P k 0 j:ℝ)+u*((P k 1 j:ℝ)-P k 0 j)+v*((P k 2 j:ℝ)-P k 0 j)) :
    Transverse (tripleFrame (P k)) S := by
  apply mesh_shift (tripleFrame ∘ P) k S z
  refine ⟨u,v,?_⟩
  intro i hi
  rw [← show meshRadix P = radix (tripleFrame ∘ P) from rfl, meet i hi]
  exact triple_equation _ _ _ _

/-- An expression of the specified arithmetic cost with leaves taken
only from the input. A finite sum uses one addition per summand,
including the first addition to zero. -/
inductive Expr (read : ℤ → Prop) : ℤ → ℕ → Prop
  | leaf {x} : read x → Expr read x 0
  | two : Expr read 2 0
  | mul {x y a b} : Expr read x a → Expr read y b → Expr read (x*y) (a+b+1)
  | add {x y a b} : Expr read x a → Expr read y b → Expr read (x+y) (a+b+1)
  | sub {x y a b} : Expr read x a → Expr read y b → Expr read (x-y) (a+b+1)
  | abs {x a} : Expr read x a → Expr read |x| (a+1)
  | sum {I : Type} [Fintype I] {f : I → ℤ} {a : ℕ} :
      (∀ i, Expr read (f i) a) → Expr read (∑ i, f i) (Fintype.card I * (a+1))

variable {I : Type} [Fintype I]
def input (P : I → Triple) (x : ℤ) :=
  ∃ k i j, x = (P k i j).num ∨ x = (P k i j).den

omit [Fintype I] in
theorem read_coord (P : I → Triple) (k : I) (i : Fin 3) (j : Fin 4) :
    Expr (input P) (rationalHomogeneous (P k i) j) 2 := by
  have a (l : Fin 3) : Expr (input P) (P k i l).num 0 := .leaf ⟨k,i,l,.inl rfl⟩
  have b (l : Fin 3) : Expr (input P) (P k i l).den 0 := .leaf ⟨k,i,l,.inr rfl⟩
  fin_cases j
  · exact ((a 0).mul (b 1)).mul (b 2)
  · exact ((a 1).mul (b 0)).mul (b 2)
  · exact ((a 2).mul (b 0)).mul (b 1)
  · exact ((b 0).mul (b 1)).mul (b 2)

omit [Fintype I] in
theorem frame_work (P : I → Triple) (k : I) :
    Expr (input P) (weight (tripleFrame (P k))) 919 := by
  let F := tripleFrame (P k)
  have d (i) : Expr (input P) (den (P k) i) 2 := read_coord _ _ i 3
  have g (i j) : Expr (input P) (num (P k) i j) 2 := read_coord _ _ i _
  have he : Expr (input P) F.h 8 := ((d 0).mul (d 1)).mul (d 2)
  have x (j) : Expr (input P) (F.base j) 8 := ((g 0 j).mul (d 1)).mul (d 2)
  have a (j) : Expr (input P) (F.a j) 17 := (((g 1 j).mul (d 0)).mul (d 2)).sub (x j)
  have b (j) : Expr (input P) (F.b j) 17 := (((g 2 j).mul (d 0)).mul (d 1)).sub (x j)
  have m (i j) : Expr (input P) (minor2 F.a F.b i j) 71 :=
    ((a i).mul (b j)).sub ((b i).mul (a j))
  have inner (i : Fin 3) :
      Expr (input P) (∑ j, |F.h*minor2 F.a F.b i j|) 246 := by
    simpa using Expr.sum (fun j => (he.mul (m i j)).abs)
  have row (i : Fin 3) : Expr (input P)
      (|F.h*F.a i|+|F.h*F.b i|+∑ j, |F.h*minor2 F.a F.b i j|) 302 :=
    ((he.mul (a i)).abs.add (he.mul (b i)).abs).add (inner i)
  simpa [weight,F] using he.abs.add (Expr.sum row)

theorem shift_work (P : I → Triple) :
    Expr (input P) (meshRadix P) (920 * Fintype.card I + 1) := by
  simpa [meshRadix,radix,mul_comm] using (Expr.two (read:=input P)).add (Expr.sum (frame_work P))

end SmallCover.Draft.Grid
