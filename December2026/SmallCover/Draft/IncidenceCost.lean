import SmallCover.Draft.IncidenceBound
import SmallCover.Draft.IncidenceQuery

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- First-order model checking on one fixed class of binary structures.
The class is described by the topological expansion bound above. The
formula family contains no constants from the input. -/
structure FixedClass where
  price : ℕ → ℕ → ℕ
  effective : Computable₂ price
  degree : ℕ
  run : ∀ {X : Type} [Fintype X] [Nonempty X] (R : X → X → Prop), Sparse R →
    ∀ (_d b : ℕ) (k : Shape b), Labels X k.1 k.2 → Run Bool
  answer : ∀ {X : Type} [Fintype X] [Nonempty X] (R : X → X → Prop) (h : Sparse R)
    (d b : ℕ) (k : Shape b) (P), (run R h d b k P).val = true ↔ sentence R P d
  work : ∀ {X : Type} [Fintype X] [Nonempty X] (R : X → X → Prop) (h : Sparse R)
    (d b : ℕ) (k : Shape b) (P), (run R h d b k P).work ≤ price d b*(Fintype.card X)^degree

variable [Fintype C]
def size (N : Set (Finset C)) := Fintype.card C + N.ncard + 1
omit [DecidableEq C] in
theorem size_pos (N : Set (Finset C)) : 0 < size N := Nat.succ_pos _

omit [DecidableEq C] in
theorem universe_size (N : Set (Finset C)) (d : ℕ) :
    Fintype.card (Point N d) ≤ (d+2)*(size N)^2 := by
  have eq : Fintype.card ↥N = N.ncard := by
    rw [← Set.Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  simp only [Point,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,eq]
  unfold size
  ring_nf
  omega

theorem computable_power {X : Type} [Primcodable X] {f : X → ℕ}
    (h : Computable f) (k : ℕ) : Computable (fun i => (f i)^k) := by
  induction k with
  | zero => simp only [pow_zero];exact Computable.const _
  | succ k ih =>
    simp only [pow_succ]
    exact Primrec.nat_mul.to_comp.comp ih h

namespace FixedClass
variable (F : FixedClass)
def prepare (d b m : ℕ) := (d+b+64)^6*m^5
def factor (d b : ℕ) := F.price d b*(d+2)^F.degree + (d+b+64)^6*(d+2)^5
def degreeAll := 2*F.degree + 10

theorem recursive : Computable₂ F.factor := by
  have a := Primrec.nat_add.to_comp
  have m := Primrec.nat_mul.to_comp
  have p : Computable (fun x : ℕ × ℕ => x.1 + 2) := a.comp Computable.fst (Computable.const 2)
  have z : Computable (fun x : ℕ × ℕ => x.1 + x.2 + 64) :=
    a.comp (a.comp Computable.fst Computable.snd) (Computable.const 64)
  exact a.comp (m.comp F.effective (computable_power p _))
    (m.comp (computable_power z _) (computable_power p _))

theorem power_bound {a m : ℕ} (h : m ≤ (d+2)*a^2) (z : 0 < a)
    {k : ℕ} (g : 2*k ≤ F.degreeAll) : m^k ≤ (d+2)^k*a^F.degreeAll := by
  apply (Nat.pow_le_pow_left h k).trans
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right z g)

def invoke (N : Set (Finset C)) (d b : ℕ) (r : rankAtMost N d) (g : Expansion N d)
    (A : Finset C) (k : Shape b) (D : Domains (Vars k.1 k.2) C) : Run Bool :=
  let v := F.run (Arc N d) (sparse r g) d b k (paint N d A D)
  ⟨v.val,v.work + prepare d b (Fintype.card (Point N d))⟩

theorem total (N : Set (Finset C)) (d b : ℕ) (r : rankAtMost N d) (g : Expansion N d) :
    CallBound (b:=b) (fun A k D => (F.invoke N d b r g A k D).work)
      (F.factor d b * (size N)^F.degreeAll) := by
  intro A k D
  have u := universe_size N d
  have z := size_pos N
  have l := F.power_bound u z (k:=F.degree) (by unfold degreeAll;omega)
  have t := F.power_bound u z (k:=5) (by unfold degreeAll;omega)
  have v := F.work (Arc N d) (sparse r g) d b k (paint N d A D)
  unfold factor
  rw [add_mul,mul_assoc,mul_assoc ((d+b+64)^6)]
  exact Nat.add_le_add (v.trans (Nat.mul_le_mul_left _ l)) (Nat.mul_le_mul_left _ t)

end FixedClass
end SmallCover.Draft.Logic.Stretch

