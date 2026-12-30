import SmallCover.Draft.TriangleCarriers

/-! Uniform coefficient and denominator size from the maximum bit height of the rational coordinates, allowing arbitrary individual denominators. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open Grid Set
variable {n : ℕ} {M : Fin n → Triple} {P : Set Point3}
def inputHeight (M : Fin n → Triple) (B : ℕ) :=
  ∀ i u j, |(M i u j).num| ≤ (2:ℤ)^B ∧ ((M i u j).den:ℤ) ≤ (2:ℤ)^B

theorem triple_product {x y z R : ℤ} (a : |x| ≤ R) (b : |y| ≤ R) (c : |z| ≤ R) :
    |x*y*z| ≤ R^3 := by
  have r := (abs_nonneg _).trans a
  rw [abs_mul,abs_mul,show R^3=R*R*R by ring]
  gcongr

theorem frame_height {B : ℕ} (h : inputHeight M B) (i : Fin n) :
    let F := tripleFrame (M i)
    let C := (2:ℤ)^(9*B)
    |F.h| ≤ C ∧ (∀ j, |F.base j| ≤ C) ∧ (∀ j, |F.a j| ≤ 2*C) ∧ (∀ j, |F.b j| ≤ 2*C) := by
  intro F C
  have bd (u) := rationalHomogeneous_bound (M i u) B
    (fun j => (h i u j).1) (fun j => (h i u j).2)
  have aux (u v w) (j) :
      |num (M i) u j * den (M i) v * den (M i) w| ≤ C := by
    have e := triple_product (bd u j.castSucc) (bd v 3) (bd w 3)
    rw [← pow_mul,show 3*B*3=9*B by omega] at e
    exact e
  refine ⟨?_,aux 0 1 2,?_,?_⟩
  · have e := triple_product (bd 0 3) (bd 1 3) (bd 2 3)
    rw [← pow_mul,show 3*B*3=9*B by omega] at e
    exact e
  · intro j
    exact (abs_sub _ _).trans (by linarith only [aux 1 0 2 j,aux 0 1 2 j])
  intro j
  exact (abs_sub _ _).trans (by linarith only [aux 2 0 1 j,aux 0 1 2 j])

theorem plane_height {B : ℕ} (h : inputHeight M B) (i : Fin n) :
    (∀ j, |planeRows M i j| ≤ (2:ℤ)^(27*B+5)) ∧ |planeBias M i| ≤ (2:ℤ)^(27*B+5) := by
  let F := tripleFrame (M i)
  let C := (2:ℤ)^(9*B)
  obtain ⟨hh,base,ha,hb⟩ := frame_height h i
  have c : 0 < C := by unfold C; positivity
  have small (j k) : |minor2 F.a F.b j k| ≤ 8*C^2 := by
    unfold minor2
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    have a := mul_le_mul (ha j) (hb k) (abs_nonneg _) (by positivity)
    have b := mul_le_mul (hb j) (ha k) (abs_nonneg _) (by positivity)
    change |F.a j| * |F.b k| ≤ 2*C*(2*C) at a
    change |F.b j| * |F.a k| ≤ 2*C*(2*C) at b
    linarith
  have m (j) : |faceNormal F j| ≤ 8*C^2 := by
    fin_cases j <;> simp [faceNormal] <;> exact small _ _
  have eq : (2:ℤ)^(27*B+5) = 32*C^3 := by
    unfold C
    rw [← pow_mul,show 27*B+5=9*B*3+5 by omega,pow_add]
    ring
  rw [eq]
  constructor
  · intro j
    rw [planeRows,abs_mul]
    exact (mul_le_mul hh (m j) (abs_nonneg _) c.le).trans (by nlinarith [pow_pos c 3])
  have aux (j) : |faceNormal F j * F.base j| ≤ 8*C^3 := by
    rw [abs_mul]
    exact (mul_le_mul (m j) (show |F.base j| ≤ C from base j) (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  change |-dotZ (faceNormal F) F.base| ≤ _
  rw [abs_neg,dotZ]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (Finset.sum_le_sum fun j _ => aux j).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num
  nlinarith [pow_pos c 3]

theorem mesh_minimum (T : Triangulated M P) {B : ℕ} (h : inputHeight M B) :
    let H := candidateDenominator n (27*B+5)
    ∃ O : Finset (Point3 × Point3), feasibleAt P O ∧
      (∀ Q, feasibleAt P Q → O.card ≤ Q.card) ∧ O.card ≤ localBudget n ∧
      ∀ p ∈ O, ∃ q x y z : ℤ, 1 ≤ q ∧ q ≤ H ∧ |x| ≤ q ∧ |y| ≤ q ∧ |z| ≤ q ∧
        p.1 = ((x:ℝ)/q,(y:ℝ)/q,(z:ℝ)/q) := by
  simpa using minimum_code (planeRows M) (planeBias M) _ (integerSpatialForms_matrix _) P
    T.cellwise (27*B+5) (fun i j => by exact_mod_cast (plane_height h i).1 j)

end SmallCover.Draft.Events
