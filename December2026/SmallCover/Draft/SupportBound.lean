import SmallCover.Draft.DivisionCount

/-! Exchange radius and a local solution bound from a quantitative
support division theorem. Construction of the geometric support and
the separator theorem are explicit missing inputs to this implication. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
open Finset Relation
set_option maxHeartbeats 1200000
variable {C : Type*} [DecidableEq C] {A B R : Finset C} {N : Set (Finset C)}
  {G : C → C → Prop} {b n : ℕ}

def Divisible (N : Set (Finset C)) (D : ℝ) :=
  ∀ R : Finset C, ∀ b : ℕ, 0 < b →
    ∃ (G : C → C → Prop) (n : ℕ) (P : Division R G n b),
      Supports N R G ∧ (P.cost:ℝ) * Real.sqrt b ≤ D * R.card

def exchangeLimit (D γ : ℝ) := ⌈(6*D)^2 / γ^2⌉₊

theorem exchange_limit {γ D : ℝ} (hd : 0 < D) (pos : 0 < γ) :
    0 < exchangeLimit D γ ∧ 6*D ≤ γ * Real.sqrt (exchangeLimit D γ) := by
  have h := Nat.le_ceil ((6*D)^2 / γ^2)
  have g : (6*D)^2 ≤ (exchangeLimit D γ:ℝ) * γ^2 :=
    (div_le_iff₀ (sq_pos_of_pos pos)).mp h
  constructor
  · exact Nat.ceil_pos.mpr (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow γ,Real.sq_sqrt (by positivity),mul_comm (γ^2)]
  exact g

theorem support_exchange {D γ : ℝ} (divs : Divisible N D) (hd : 0 < D)
    (pos : 0 < γ) (small : γ ≤ 1) (left : feasible N A) (right : feasible N B)
    (bad : (1+γ)*B.card < (A.card:ℝ)) : ∃ T, Move N (exchangeLimit D γ) A T := by
  obtain ⟨nz,h⟩ := exchange_limit hd pos
  obtain ⟨G,n,P,sup,cost⟩ := divs (changed A B) _ nz
  apply division_exchange pos small left right sup P _ bad
  apply le_of_mul_le_mul_left _ hd
  nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) P.cost),
    mul_le_mul_of_nonneg_left cost pos.le]

theorem support_solution [Fintype C] {D γ : ℝ} (divs : Divisible N D) (hd : 0 < D)
    (pos : 0 < γ) (small : γ ≤ 1) (bench : feasible N B) :
    ∃ T n, Path N (exchangeLimit D γ) Finset.univ T n ∧ n ≤ Fintype.card C ∧
      feasible N T ∧ (T.card : ℝ) ≤ (1+γ)*B.card :=
  approximate bench γ _ (fun _ left => support_exchange divs hd pos small left bench)

end SmallCover.Draft.Exchange
