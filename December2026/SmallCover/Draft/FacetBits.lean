import SmallCover.Draft.SpatialMarks
import SmallCover.Draft.PlanarMarks
import SmallCover.WitnessBits

/-! Word bounds for every scalar in the two-variable feasibility kernel. Both elimination rounds are accounted for even on rejected tests. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Events Grid
def bounded (B : ℕ) (r : Cut) := RatBits r.a B ∧ RatBits r.b B ∧ RatBits r.c B
def ready {m : ℕ} (B : ℕ) (g : Fin m → Cut) := m ≤ 6 ∧ ∀ i, bounded B (g i)
def digits (B : ℕ) := 4*(4*B+1)+1
def countRows (r : ℕ) := r+r*r
def allRows (r : ℕ) := r+countRows r+countRows (countRows r)
def feasibleWork (r : ℕ) := 32*allRows r

theorem kernel_size {m B : ℕ} (g : Fin m → Cut) (h : ready B g) :
    let r := Sum.elim simplex g
    let A : Matrix (Fin 3 ⊕ Fin m) (Fin 2) ℚ := fun i => ![(r i).a,(r i).b]
    let b := fun i => (r i).c
    Fintype.card (Fin 3 ⊕ Fin m) + Fintype.card (FMRow (Fin 3 ⊕ Fin m)) +
      Fintype.card (FMRow (FMRow (Fin 3 ⊕ Fin m))) ≤ 8289 ∧
    (∀ i j, RatBits (A i j) B) ∧ (∀ i, RatBits (b i) B) ∧
    (∀ i j, RatBits (fmMatrix A i j) (4*B+1)) ∧ (∀ i, RatBits (fmRhs A b i) (4*B+1)) ∧
    (∀ i, RatBits (fmRhs (fmMatrix A) (fmRhs A b) i) (digits B)) := by
  intro r A b
  have one := ratBits_one.mono (Nat.zero_le B)
  have z := ratBits_zero B
  have init : ∀ i, bounded B (r i) := by
    rintro (i|i)
    · fin_cases i
      · exact ⟨one.neg,z,z⟩
      · exact ⟨z,one.neg,z⟩
      exact ⟨one,one,one⟩
    exact h.2 i
  have a : ∀ i j, RatBits (A i j) B := by
    intro i j; fin_cases j
    · exact (init i).1
    exact (init i).2.1
  have bnd : ∀ i, RatBits (b i) B := fun i => (init i).2.2
  have f := fmMatrix_bits A B a
  have u := fmRhs_bits A b B a bnd
  refine ⟨?_,a,bnd,f,u,fmRhs_bits _ _ _ f u⟩
  simp only [FMRow,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
  have e : 3+m ≤ 9 := by have := h.1; omega
  have d := Nat.add_le_add e (Nat.mul_le_mul e e)
  exact Nat.add_le_add (Nat.add_le_add e d) (Nat.add_le_add d (Nat.mul_le_mul d d))

theorem charge_kernel {m B : ℕ} {g : Fin m → Cut} (h : ready B g) :
    feasibleWork (3+m) ≤ 265248 := by
  have e : 3+m ≤ 9 := by have := h.1; omega
  have d := Nat.add_le_add e (Nat.mul_le_mul e e)
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add e d) (Nat.add_le_add d (Nat.mul_le_mul d d)))

def smallTriple (p : Triple) (B : ℕ) := ∀ i j, RatBits (p i j) B
theorem small_upper {p : Triple} {B : ℕ} (h : smallTriple p B) (i : Fin 3)
    {t : ℚ} (a : RatBits t B) (s : Bool) : bounded (B+B+1) (upper p i t s) :=
  ⟨(h 1 i).sub (h 0 i),(h 2 i).sub (h 0 i),a.sub (h 0 i)⟩
theorem small_lower {p : Triple} {B : ℕ} (h : smallTriple p B) (i : Fin 3)
    {t : ℚ} (a : RatBits t B) (s : Bool) : bounded (B+B+1) (lower p i t s) :=
  ⟨(h 0 i).sub (h 1 i),(h 0 i).sub (h 2 i),(h 0 i).sub a⟩

def boxRows (p : Triple) (z : Grid3) : Fin 6 → Cut :=
  ![lower p 0 z.1 true,upper p 0 (z.1+1) true,
    lower p 1 z.2.1 true,upper p 1 (z.2.1+1) true,
    lower p 2 z.2.2 true,upper p 2 (z.2.2+1) true]
def rayRows (p : Triple) (x y z : ℚ) : Fin 5 → Cut :=
  ![lower p 0 x false,upper p 0 x false,lower p 1 y false,upper p 1 y false,
    lower p 2 z true]
theorem box_call (p : Triple) (z : Grid3) : test (boxRows p z) = boxHit p z := rfl
theorem ray_call (p : Triple) (x y z : ℚ) : test (rayRows p x y z) = rayHit p x y z := rfl

theorem box_certificate {p : Triple} {B : ℕ} (h : smallTriple p B) (z : Grid3)
    (x : RatBits (z.1:ℚ) B) (y : RatBits (z.2.1:ℚ) B) (w : RatBits (z.2.2:ℚ) B) :
    ready (B+1+(B+1)+1) (boxRows p z) := by
  have e : smallTriple p (B+1) := fun i j => (h i j).mono (by omega)
  refine ⟨by decide,?_⟩
  intro i; fin_cases i
  · exact small_lower e _ (x.mono (by omega)) _
  · exact small_upper e _ (x.add ratBits_one) _
  · exact small_lower e _ (y.mono (by omega)) _
  · exact small_upper e _ (y.add ratBits_one) _
  · exact small_lower e _ (w.mono (by omega)) _
  exact small_upper e _ (w.add ratBits_one) _

theorem ray_certificate {p : Triple} {B : ℕ} (h : smallTriple p B) {x y z : ℚ}
    (a : RatBits x B) (b : RatBits y B) (c : RatBits z B) :
    ready (B+B+1) (rayRows p x y z) := by
  refine ⟨by decide,?_⟩
  intro i; fin_cases i
  · exact small_lower h _ a _
  · exact small_upper h _ a _
  · exact small_lower h _ b _
  · exact small_upper h _ b _
  exact small_lower h _ c _

end SmallCover.Draft.Ray
