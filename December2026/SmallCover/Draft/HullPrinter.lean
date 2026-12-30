import SmallCover.Draft.StrictEmbedding
import Mathlib.Data.Rat.Floor

/-! Rational arithmetic for the tube generator. A point is specified by its endpoint and the three signs selecting a cube corner. Only a consecutive numbering of the active nodes is needed. -/
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000
open Node

variable {E V : Type}
def nominalQ (e : ℚ) : Node E V → Fin 3 → ℚ
  | tip _ => fun _ => 0
  | turn _ c i => fun j =>
    if i = 3*j.val+1 then -5/8+4*(c j:ℚ)*e else
      if i = 3*j.val+2 then -5/8+4*(c j:ℚ)*e+1-e else 1/4
  | remote _ d => fun j => if j = d+1 then 9/8 else 1/4
  | _ => fun _ => 1/4

def cubeRes (e : ℚ) : ℤ := ⌈100/e⌉
def refineBy (m : ℕ) : ℤ := 101*((m:ℤ)+1)^6
def levelD (e : ℚ) (m : ℕ) := cubeRes e * refineBy m
def unitStep (e : ℚ) (m : ℕ) := 2000*cubeRes e * levelD e m ^2
def outputDen (e : ℚ) (m : ℕ) := unitStep e m * levelD e m

def numerator (e : ℚ) (m : ℕ) (i : ℤ) (u : Node E V) (k : Fin 3) : ℤ :=
  refineBy m * ⌊(cubeRes e:ℚ) * nominalQ e u k⌋ + i^(k.val+1)
def writeCorner (e : ℚ) (m : ℕ) (i : ℤ) (u : Node E V) (sgn : Fin 3 → Bool) :
    Fin 3 → ℤ := fun k =>
  unitStep e m * numerator e m i u k + if sgn k then -1 else 1

theorem nominal_cast (e : ℚ) (u : Node E V) (k : Fin 3) :
    (nominalQ e u k:ℝ) = nominal e u k := by
  cases u <;> simp [nominalQ,nominal,succAxis,start] <;> split_ifs <;> norm_num

theorem res_cast (e : ℚ) : cubeRes e = resolution e := by
  rw [cubeRes,resolution,← Rat.ceil_cast (α:=ℝ)]
  norm_num

variable [Fintype E] (H : E → Class → V) (A : Finset Class) (e : ℚ)
theorem d_cast : levelD e (activeNodes H A).card = denominator H A e := by
  rw [levelD,res_cast]
  rfl
theorem out_cast : outputDen e (activeNodes H A).card = widthDen H A e := by
  rw [outputDen,unitStep,d_cast,res_cast,widthDen]
  ring

theorem num_cast [Numbering (Node E V)] (u : Node E V) (k : Fin 3) :
    numerator e (activeNodes H A).card (number (activeNodes H A) u) u k =
      lattice H A e u k := by
  unfold numerator
  rw [← Rat.floor_cast (α:=ℝ),Rat.cast_mul,nominal_cast,Rat.cast_intCast,res_cast]
  have eq : ∀ i : ℤ, i^(k.val+1) = moment i k := by
    intro i
    fin_cases k <;> simp [moment]
  rw [eq]
  rfl

end SmallCover.Draft.Stars
