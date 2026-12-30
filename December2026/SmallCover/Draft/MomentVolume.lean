import SmallCover.Draft.SolidInterior
import Mathlib.Data.Int.ModEq

/-! Rational straight-line perturbation. A determinant reduced modulo a common scale is a nonzero Vandermonde product smaller than the scale. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

abbrev TripleZ := Fin 3 → ℤ
def vol {R : Type} [CommRing R] (a b c x : Fin 3 → R) :=
  ((b 1-a 1)*(c 2-a 2)-(b 2-a 2)*(c 1-a 1))*(x 0-a 0) +
  ((b 2-a 2)*(c 0-a 0)-(b 0-a 0)*(c 2-a 2))*(x 1-a 1) +
  ((b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0))*(x 2-a 2)
def moment (i : ℤ) : TripleZ := ![i,i^2,i^3]
def jitter (D : ℤ) (a : TripleZ) (i : ℤ) : TripleZ :=
  fun j => D*a j + moment i j

theorem moment_det (i j k l : ℤ) :
    vol (moment i) (moment j) (moment k) (moment l) =
      (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k) := by
  simp [vol,moment]
  ring
theorem det_reduce (D : ℤ) (a b c x : TripleZ) (i j k l : ℤ) :
    vol (jitter D a i) (jitter D b j) (jitter D c k) (jitter D x l) ≡
      vol (moment i) (moment j) (moment k) (moment l) [ZMOD D] := by
  have r (u : TripleZ) (n : ℤ) (d) : jitter D u n d ≡ moment n d [ZMOD D] := by
    simp [Int.ModEq,jitter,Int.add_emod]
  have s (u : TripleZ) (n : ℤ) (d) := (r u n d).sub (r a i d)
  have g (m n d : Fin 3) :=
    (((s b j m).mul (s c k n)).sub ((s b j n).mul (s c k m))).mul (s x l d)
  exact ((g 1 2 0).add (g 2 0 1)).add (g 0 1 2)

def Valid4 (U i j k l : ℤ) :=
  (0 ≤ i ∧ i ≤ U) ∧ (0 ≤ j ∧ j ≤ U) ∧ (0 ≤ k ∧ k ≤ U) ∧ (0 ≤ l ∧ l ≤ U) ∧
  j ≠ i ∧ k ≠ i ∧ l ≠ i ∧ k ≠ j ∧ l ≠ j ∧ l ≠ k

theorem jitter_volume {D U i j k l : ℤ} (hd : U^6 < D) (h : Valid4 U i j k l)
    (a b c x : TripleZ) :
    vol (jitter D a i) (jitter D b j) (jitter D c k) (jitter D x l) ≠ 0 := by
  have c₁ := det_reduce D a b c x i j k l
  rw [moment_det] at c₁
  rcases h with ⟨i',j',k',l',a₁,a₂,a₃,a₄,a₅,a₆⟩
  have nz : (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k) ≠ 0 := by
    simp only [ne_eq,mul_eq_zero,sub_eq_zero]
    tauto
  have le : |(j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k)| ≤ U^6 := by
    simp only [abs_mul]
    rw [show U^6 = U*U*U*U*U*U by ring]
    have hU : 0 ≤ U := by omega
    gcongr <;> first | positivity | omega | (rw [abs_le]; omega)
  intro zero
  rw [zero] at c₁
  have dv := Int.modEq_zero_iff_dvd.mp c₁.symm
  exact (not_le_of_gt (le.trans_lt hd)) (Int.le_of_dvd (abs_pos.mpr nz) ((dvd_abs _ _).mpr dv))

def liftPoint (B : ℤ) (x : TripleZ) : Space := fun j => (x j:ℝ)/B
theorem scale_volume {B : ℤ} (hb : 0 < B) {a b c x : TripleZ}
    (h : vol a b c x ≠ 0) : vol (liftPoint B a) (liftPoint B b) (liftPoint B c) (liftPoint B x) ≠ 0 := by
  have eq : vol (liftPoint B a) (liftPoint B b) (liftPoint B c) (liftPoint B x) =
      ((vol a b c x:ℤ):ℝ)/(B:ℝ)^3 := by
    simp only [vol,liftPoint,Int.cast_sub,Int.cast_add,Int.cast_mul,← sub_div]
    ring
  rw [eq]
  exact div_ne_zero (by exact_mod_cast h) (by positivity)

theorem vol_combo (a b c x y : Space) (s t : ℝ) (e : s+t=1) :
    vol a b c (s • x + t • y) = s*vol a b c x + t*vol a b c y := by
  have eq : t = 1-s := by linarith
  rw [eq]
  simp only [vol,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem vol_left (a b c : Space) : vol a b c a = 0 := by simp [vol]
theorem vol_second (a b c : Space) : vol a b c b = 0 := by unfold vol; ring
theorem vol_third (a b c : Space) : vol a b c c = 0 := by unfold vol; ring

end SmallCover.Draft.Stars
