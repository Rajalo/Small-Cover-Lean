import SmallCover.Draft.Shifts

/-! Uniform polynomial bounds. The exponent of a Major proof is chosen before the input, which includes both accuracy parameters. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Shifts
variable {I : Type} {x f g : I → ℕ}
def Major (x f : I → ℕ) := ∃ d : ℕ, ∀ i, f i ≤ (x i + 2)^d

theorem Major.input (h : ∀ i, f i ≤ x i) : Major x f :=
  ⟨1,fun i => by rw [pow_one]; exact (h i).trans (Nat.le_add_right _ _)⟩
theorem Major.self (x : I → ℕ) : Major x x := Major.input fun _ => le_rfl
theorem Major.num (x : I → ℕ) (c : ℕ) : Major x (fun _ => c) :=
  ⟨c,fun i => (Nat.lt_two_pow_self (n:=c)).le.trans (Nat.pow_le_pow_left (by omega) _)⟩
theorem Major.mono (a : Major x f) (e : ∀ i, g i ≤ f i) : Major x g := by
  obtain ⟨d,b⟩ := a
  exact ⟨d,fun i => (e i).trans (b i)⟩
theorem Major.mul (a : Major x f) (b : Major x g) : Major x (fun i => f i*g i) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,k⟩ := b
  exact ⟨d+e,fun i => by rw [pow_add]; exact Nat.mul_le_mul (h i) (k i)⟩
theorem Major.add (a : Major x f) (b : Major x g) : Major x (fun i => f i+g i) := by
  obtain ⟨d,h⟩ := a
  obtain ⟨e,k⟩ := b
  refine ⟨d+e+1,fun i => ?_⟩
  have l := (h i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right d e))
  have r := (k i).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left e d))
  rw [pow_succ]
  exact (Nat.add_le_add l r).trans (by rw [← mul_two]; gcongr; omega)
theorem Major.larger (a : Major x f) (b : Major x g) :
    Major x (fun i => max (f i) (g i)) :=
  (a.add b).mono fun i => by omega
theorem Major.pow (a : Major x f) (r : ℕ) : Major x (fun i => f i ^ r) := by
  obtain ⟨d,h⟩ := a
  exact ⟨d*r,fun i => by rw [pow_mul]; exact Nat.pow_le_pow_left (h i) r⟩

def spanTiles (η : ℝ) := ⌈8/η⌉₊
def density (δ : ℝ) := ⌈1/δ⌉₊
theorem parameters {η δ : ℝ} (h : 0 < η) (e : η ≤ 1) (p : 0 < δ) (r : δ ≤ 1) :
    let M := spanTiles η
    let q := density δ
    0 < M ∧ 0 < q ∧ 8 ≤ η*M ∧ 1 ≤ δ*q ∧ (M:ℝ)*q^2 ≤ 36/(η*δ^2) := by
  intro M q
  have i : (8:ℝ) ≤ η*M := (div_le_iff₀' h).mp (Nat.le_ceil _)
  have j : (1:ℝ) ≤ δ*q := (div_le_iff₀' p).mp (Nat.le_ceil _)
  have a : η*M ≤ 9 := by
    have := (lt_div_iff₀' h).mp (show (M:ℝ)-1 < 8/η by
      linarith [show (M:ℝ) < 8/η+1 from Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 8/η)])
    linarith
  have b : δ*q ≤ 2 := by
    have := (lt_div_iff₀' p).mp (show (q:ℝ)-1 < 1/δ by
      linarith [show (q:ℝ) < 1/δ+1 from Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 1/δ)])
    linarith
  refine ⟨Nat.pos_of_ne_zero (fun eq => by rw [eq] at i; norm_num at i),
    Nat.pos_of_ne_zero (fun eq => by rw [eq] at j; norm_num at j),i,j,?_⟩
  rw [le_div_iff₀ (by positivity)]
  convert mul_le_mul a (pow_le_pow_left₀ (by positivity) b 2) (sq_nonneg _) (by norm_num) using 1 <;> ring

end SmallCover.Draft.Scheme
