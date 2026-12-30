import SmallCover.Draft.VegasCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

theorem absolute {r : ℚ} (h : |r.num| ≤ (2:ℤ)^B) : |(r:ℝ)| ≤ (2:ℝ)^B := by
  have d : (1:ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have g : |(r.num:ℝ)| ≤ (2:ℝ)^B := by exact_mod_cast h
  rw [Rat.cast_def,abs_div,abs_of_nonneg (Nat.cast_nonneg r.den : (0:ℝ) ≤ r.den)]
  exact (div_le_self (abs_nonneg _) d).trans g

theorem location (T : Triangulated M P) (co : IsCompact P) (ht : inputHeight M B)
    (h : z ∈ occupiedGrid P) (j : Fin 3) : |gridCoordinates z j| ≤ (2:ℤ)^(B+1) := by
  obtain ⟨x,a,b⟩ := h
  have u := vertex_bound T co j (-(2:ℝ)^B) (2^B)
    (fun i v => abs_le.mp (absolute (ht i v j).1)) x (interior_subset a)
  have g := interior_subset b
  have p : (gridCoordinates z j:ℝ) ≤ coordinate3 j x ∧
      coordinate3 j x ≤ (gridCoordinates z j:ℝ)+1 := by
    fin_cases j
    · exact ⟨g.1,g.2.1⟩
    · exact ⟨g.2.2.1,g.2.2.2.1⟩
    · exact g.2.2.2.2
  have r : |(gridCoordinates z j:ℝ)| ≤ (2:ℝ)^(B+1) := by
    have v : (1:ℝ) ≤ 2^B := one_le_pow₀ (by norm_num)
    rw [pow_succ,abs_le]
    constructor <;> linarith [u.1,u.2]
  exact_mod_cast r

def width (B : ℕ) := 28*B+8

theorem offset_bits (T : Triangulated M P) (co : IsCompact P) (ht : inputHeight M B)
    (h : z ∈ occupiedGrid P) (i : Fin n) : RatBits (displacement M z i) (width B) := by
  apply ratBits_integer
  unfold shiftedOffset
  have bound : |∑ k : Fin 3, planeRows M i k * gridCoordinates z k| ≤
      3*(2:ℤ)^(27*B+5+(B+1)) := by
    rw [pow_add]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hb (k : Fin 3) : |planeRows M i k * gridCoordinates z k| ≤
        (2:ℤ)^(27*B+5)*2^(B+1) := by
      rw [abs_mul]
      exact mul_le_mul ((plane_height ht i).1 k) (location T co ht h k) (abs_nonneg _) (by positivity)
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun k _ => hb k)
  have g := (plane_height ht i).2.trans (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2)
    (Nat.le_add_right _ (B+1)))
  apply (abs_add_le _ _).trans
  rw [show width B = 27*B+5+(B+1)+2 by unfold width; omega,pow_add _ _ 2]
  linarith

end SmallCover.Draft.Vegas

