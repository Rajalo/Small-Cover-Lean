import SmallCover.Draft.OrderedTubes
import SmallCover.RationalBits

/-! Bit size for the emitted coordinates. The bound is polynomial in the input length even when the reciprocal approximation allowance has exponential magnitude. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {E V : Type} {A : Finset Class} {e : ℚ} {B : ℕ}

theorem res_bits (p : 0 < (e:ℝ)) (h : RatBits e B) :
    0 < cubeRes e ∧ cubeRes e ≤ 2^(B+7) := by
  have pe : 0 < e := by exact_mod_cast p
  obtain ⟨a,d,eq,hd,_,g⟩ := h
  have d1 : (1:ℚ) ≤ d := by exact_mod_cast hd
  have dp : (0:ℚ) < d := by linarith
  have ae : (a:ℚ) = e*d := (div_eq_iff dp.ne').mp eq.symm
  have ap : (0:ℚ) < a := ae.symm ▸ mul_pos pe dp
  have al : 1 ≤ a := by exact_mod_cast (show (0:ℤ) < a by exact_mod_cast ap)
  have d2 : (d:ℚ) ≤ 2^B := by exact_mod_cast g
  have a1 : (1:ℚ) ≤ a := by exact_mod_cast al
  have z : (1:ℚ) ≤ e*2^B := (a1.trans ae.le).trans (mul_le_mul_of_nonneg_left d2 pe.le)
  rw [cubeRes,Int.ceil_pos,Int.ceil_le]
  refine ⟨by positivity,?_⟩
  push_cast
  rw [div_le_iff₀ pe,pow_add]
  norm_num
  linarith

def hullBits (B m : ℕ) := 11+(B+7)+(B+7+(7+(m+1)*6))*3
theorem output_bits (p : 0 < (e:ℝ)) (h : RatBits e B) (m : ℕ) :
    0 < outputDen e m ∧ outputDen e m ≤ 2^hullBits B m := by
  obtain ⟨cp,cu⟩ := res_bits p h
  have x : (m:ℤ)+1 ≤ (2:ℤ)^(m+1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n:=m+1)).le
  have f : 0 < refineBy m := by unfold refineBy; positivity
  have a : refineBy m ≤ (2:ℤ)^(7+(m+1)*6) := by
    rw [refineBy,pow_add,pow_mul]
    exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) x 6)
      (by positivity) (by positivity)
  have l : 0 < levelD e m := mul_pos cp f
  have u : levelD e m ≤ (2:ℤ)^(B+7+(7+(m+1)*6)) := by
    rw [pow_add]
    exact mul_le_mul cu a f.le (by positivity)
  have eq : outputDen e m = 2000*cubeRes e*levelD e m^3 := by
    unfold outputDen unitStep; ring
  rw [eq]
  refine ⟨by positivity,?_⟩
  rw [hullBits,pow_add,pow_mul (2:ℤ) _ 3,pow_add (2:ℤ) 11]
  exact mul_le_mul (mul_le_mul (by norm_num) cu cp.le (by positivity))
    (pow_le_pow_left₀ l.le u 3) (by positivity) (by positivity)

def recordWidth (B m : ℕ) := hullBits B (2*m)+2
theorem record_size [DecidableEq E] [DecidableEq V] [Fintype E] (H : E → Class → V)
    {W : List (Wire E A)} (all : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) (h : RatBits e B) :
    let D := outputDen e (roster H W).length
    let a := recordWidth B W.length
    0 < D ∧ D ≤ 2^a ∧ ∀ w k j, |emit H W e w k j| ≤ 2^a := by
  intro D a
  have k : (roster H W).length ≤ 2*W.length := by
    rw [← names_length H W]
    exact (List.dedup_sublist (names H W)).length_le
  have m : hullBits B (roster H W).length ≤ hullBits B (2*W.length) := by unfold hullBits; omega
  obtain ⟨d,g⟩ := output_bits r.hp h (roster H W).length
  have u := g.trans (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) m)
  unfold a recordWidth
  rw [pow_add]
  refine ⟨d,by unfold D; linarith,?_⟩
  intro w b i
  exact (emitted_bound H all r w b i).trans (by linarith)

end SmallCover.Draft.Stars
