import SmallCover.Draft.EffectiveScheme

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 600000

open Set Grid Events Exchange Density Relation

open Logic Stretch

/-! Express the full connected bound in just the two integer accuracy
parameters. In particular we do not presume that model-checking time
is monotone in the rank or formula size. -/

theorem raise_constant {c : ℝ} (h : ExchangeInput c) : ExchangeInput (⌈c⌉₊:ℝ) := by
  intro I _ _ R p Y f A B a b r z u gr ne
  obtain ⟨Z,W,i,j,cost,d,t⟩ := h R p Y f A B a b r z u gr ne
  exact ⟨Z,W,i,j,cost.trans (div_le_div_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)),d,t⟩

def budgetCeil (C r : ℕ) := 16*C*r^2

theorem reciprocal {η : ℝ} (p : 0 < η) (C : ℕ) :
    spanTiles η ≤ 8*density η ∧
    ⌈(C:ℝ)/(η/4)^2⌉₊ ≤ budgetCeil C (density η) := by
  have a : 1/η ≤ (density η:ℝ) := Nat.le_ceil _
  constructor
  · apply Nat.ceil_le.mpr
    push_cast
    rw [show 8/η = 8*(1/η) by ring]
    exact mul_le_mul_of_nonneg_left a (by norm_num)
  · apply Nat.ceil_le.mpr
    unfold budgetCeil
    push_cast
    rw [show (C:ℝ)/(η/4)^2 = 16*C*(1/η)^2 by field_simp; ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a 2) (by positivity)

variable (F : FixedClass)

def cumulative (q b : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (F.factor ((q+1)^2) 0)
    (fun i a => a + F.factor ((q+1)^2) (i+1)) b

theorem cumulative_bound (q : ℕ) {b u : ℕ} (h : b ≤ u) :
    F.factor ((q+1)^2) b ≤ cumulative F q u := by
  induction u with
  | zero => rw [Nat.eq_zero_of_le_zero h]; exact le_rfl
  | succ u ih =>
    change _ ≤ cumulative F q u + F.factor ((q+1)^2) (u+1)
    rcases h.eq_or_lt with rfl|l
    · exact Nat.le_add_left _ _
    exact (ih (Nat.le_of_lt_succ l)).trans (Nat.le_add_right _ _)

def scFactor (C d r q : ℕ) :=
  (8*r+q+budgetCeil C r+cumulative F q (budgetCeil C r)+2)^d

theorem compute_sum {f : ℕ → ℕ → ℕ} (cf : Computable₂ f) :
    Computable₂ (fun x n => Nat.rec (motive := fun _ => ℕ) (f x 0)
      (fun i a => a + f x (i+1)) n) := by
  have a := Primrec.nat_add.to_comp
  have pt : Computable (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.1) := Computable.fst.comp Computable.fst
  have idx : Computable (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.1) := Computable.fst.comp Computable.snd
  have acc : Computable (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.2) := Computable.snd.comp Computable.snd
  have hh : Computable₂ (fun (x : ℕ × ℕ) (p : ℕ × ℕ) => p.2 + f x.1 (p.1+1)) :=
    a.comp acc (cf.comp pt (a.comp idx (Computable.const 1)))
  have g : Computable (fun x : ℕ × ℕ => f x.1 0) := cf.comp Computable.fst (Computable.const 0)
  have h : Computable (fun x : ℕ × ℕ => x.2) := Computable.snd
  exact Computable.nat_rec h g hh

theorem effective_factor (C d : ℕ) : Computable₂ (scFactor F C d) := by
  let t := fun z : ℕ × ℕ => (z.2+1)^2
  let u := fun z : ℕ × ℕ => budgetCeil C z.1
  have a := Primrec.nat_add.to_comp
  have m := Primrec.nat_mul.to_comp
  have idr : Computable fun z : ℕ × ℕ => z.1 := Computable.fst
  have idq : Computable fun z : ℕ × ℕ => z.2 := Computable.snd
  have ct : Computable t := computable_power (a.comp idq (Computable.const 1)) 2
  have cu : Computable u := m.comp (Computable.const (16*C)) (computable_power idr 2)
  have w : Computable (fun z : ℕ × ℕ => cumulative F z.2 (u z)) :=
    (compute_sum F.recursive).comp ct cu
  have res := computable_power (a.comp (a.comp (a.comp (a.comp
    (m.comp (Computable.const 8) idr) idq) cu) w) (Computable.const 2)) d
  exact res

theorem sc_estimate {η : ℝ} (p : 0 < η) (C d n B q : ℕ) :
    scTime F.checker d n B (spanTiles η) q ⌈(C:ℝ)/(η/4)^2⌉₊ ≤
      scFactor F C d (density η) q * (n+B+1)^d := by
  obtain ⟨a,b⟩ := reciprocal p C
  have g := cumulative_bound F q b
  unfold scTime scFactor paramCost
  apply Nat.mul_le_mul_right
  apply Nat.pow_le_pow_left
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add a le_rfl) b) g) le_rfl

end SmallCover.Draft.Scheme.Citations

