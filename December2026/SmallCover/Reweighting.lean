import SmallCover.Basic

/-!
# The verified weight-doubling argument

This file proves the paper's update cap. Every lightness test is part of
`LightTrace`; there is no hypothesis that arbitrary random samples are nets.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

variable {Point Candidate : Type*} [Fintype Candidate]

omit [Fintype Candidate] in
theorem sum_bump (hit : Candidate → Point → Prop) (c : Candidate → ℕ)
    (x : Point) (O : Finset Candidate) :
    (∑ f ∈ O, bump hit c x f) = (∑ f ∈ O, c f) + (O.filter (fun f => hit f x)).card := by
  simp [bump, Finset.sum_add_distrib]

theorem trace_budget (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (O : Finset Candidate) (hcover : Covers hit demand O)
    {t : ℕ} {c : Candidate → ℕ} (ht : LightTrace hit demand k t c) :
    t ≤ ∑ f ∈ O, c f := by
  induction ht with
  | zero => simp
  | @step t c prior x hx light ih =>
    obtain ⟨f, hf, hfx⟩ := hcover x hx
    have hnonempty : (O.filter (fun f => hit f x)).Nonempty :=
      ⟨f, Finset.mem_filter.mpr ⟨hf, hfx⟩⟩
    have hcard : 1 ≤ (O.filter (fun f => hit f x)).card :=
      Finset.one_le_card.mpr hnonempty
    rw [sum_bump]
    omega

def growth (k : ℕ) : ℝ := 1 + 1 / (2 * (k : ℝ))

theorem growth_pos (k : ℕ) : 0 < growth k := by
  unfold growth
  positivity

theorem light_growth (hit : Candidate → Point → Prop) (k : ℕ) (hk : 0 < k)
    (c : Candidate → ℕ) (x : Point)
    (hlight : (2 * (k : ℝ)) * hitMass hit c x ≤ mass c) :
    mass (bump hit c x) ≤ mass c * growth k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hden : 0 < 2 * (k : ℝ) := by positivity
  have hh : hitMass hit c x ≤ mass c / (2 * (k : ℝ)) :=
    (le_div_iff₀ hden).mpr (by nlinarith [hlight])
  rw [mass_bump]
  calc
    mass c + hitMass hit c x ≤ mass c + mass c / (2 * (k : ℝ)) :=
      add_le_add_left hh _
    _ = mass c * growth k := by unfold growth; ring

theorem trace_mass_upper (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (hk : 0 < k) {t : ℕ} {c : Candidate → ℕ}
    (ht : LightTrace hit demand k t c) :
    mass c ≤ (Fintype.card Candidate : ℝ) * growth k ^ t := by
  induction ht with
  | zero => simp [mass_zero]
  | @step t c prior x hx light ih =>
    calc
      mass (bump hit c x) ≤ mass c * growth k := light_growth hit k hk c x light
      _ ≤ ((Fintype.card Candidate : ℝ) * growth k ^ t) * growth k :=
        mul_le_mul_of_nonneg_right ih (growth_pos k).le
      _ = (Fintype.card Candidate : ℝ) * growth k ^ (t + 1) := by
        rw [pow_succ]; ring

theorem trace_log_lower [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    {t : ℕ} {c : Candidate → ℕ} (ht : LightTrace hit demand k t c) :
    (t : ℝ) * Real.log 2 ≤ (k : ℝ) * Real.log (mass c) := by
  have hbudget : (t : ℝ) ≤ ∑ f ∈ O, (c f : ℝ) := by
    exact_mod_cast trace_budget hit demand k O hcover ht
  have hlogtwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogmass : 0 ≤ Real.log (mass c) := Real.log_nonneg (mass_one_le c)
  have hterm : ∀ f, (c f : ℝ) * Real.log 2 ≤ Real.log (mass c) := by
    intro f
    simpa only [weight, Real.log_pow] using
      Real.log_le_log (weight_pos c f) (weight_le_mass c f)
  have hcard : (O.card : ℝ) ≤ (k : ℝ) := by exact_mod_cast hsize
  calc
    (t : ℝ) * Real.log 2 ≤ (∑ f ∈ O, (c f : ℝ)) * Real.log 2 :=
      mul_le_mul_of_nonneg_right hbudget hlogtwo
    _ = ∑ f ∈ O, (c f : ℝ) * Real.log 2 := Finset.sum_mul ..
    _ ≤ ∑ _f ∈ O, Real.log (mass c) := Finset.sum_le_sum fun f _ => hterm f
    _ = (O.card : ℝ) * Real.log (mass c) := by simp
    _ ≤ (k : ℝ) * Real.log (mass c) := mul_le_mul_of_nonneg_right hcard hlogmass

theorem trace_log_upper [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (hk : 0 < k) {t : ℕ} {c : Candidate → ℕ}
    (ht : LightTrace hit demand k t c) :
    Real.log (mass c) ≤ Real.log (Fintype.card Candidate : ℝ) + (t : ℝ) / (2 * k) := by
  have hcard : 0 < (Fintype.card Candidate : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hg := growth_pos k
  have hlog := Real.log_le_log (mass_pos c) (trace_mass_upper hit demand k hk ht)
  rw [Real.log_mul (ne_of_gt hcard) (pow_ne_zero _ (ne_of_gt hg)), Real.log_pow] at hlog
  have hlg : Real.log (growth k) ≤ 1 / (2 * (k : ℝ)) := by
    calc
      Real.log (growth k) ≤ growth k - 1 := Real.log_le_sub_one_of_pos hg
      _ = 1 / (2 * (k : ℝ)) := by unfold growth; ring
  have hmul := mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg t : (0 : ℝ) ≤ t)
  calc
    Real.log (mass c) ≤ Real.log (Fintype.card Candidate : ℝ) +
        (t : ℝ) * Real.log (growth k) := hlog
    _ ≤ Real.log (Fintype.card Candidate : ℝ) + (t : ℝ) * (1 / (2 * k)) :=
      add_le_add_left hmul _
    _ = _ := by ring

theorem trace_log_bound [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k b : ℕ) (hk : 0 < k) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    {t : ℕ} {c : Candidate → ℕ} (ht : LightTrace hit demand k t c) :
    (t : ℝ) * (Real.log 2 - 1 / 2) ≤ (k : ℝ) * b * Real.log 2 := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hcard : 0 < (Fintype.card Candidate : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hMreal : (Fintype.card Candidate : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast hM
  have hlogM : Real.log (Fintype.card Candidate : ℝ) ≤ (b : ℝ) * Real.log 2 := by
    simpa only [Real.log_pow] using Real.log_le_log hcard hMreal
  have hlo := trace_log_lower hit demand k O hcover hsize ht
  have hup := trace_log_upper hit demand k hk ht
  have hcancel : (k : ℝ) * ((t : ℝ) / (2 * k)) = (t : ℝ) / 2 := by
    field_simp
    ring
  have hmul := mul_le_mul_of_nonneg_left hup hkR.le
  have hmulM := mul_le_mul_of_nonneg_left hlogM hkR.le
  nlinarith

/-- The exact integer update cap from the manuscript. -/
theorem trace_length_lt_cap [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k b : ℕ) (hk : 0 < k) (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    {t : ℕ} {c : Candidate → ℕ} (ht : LightTrace hit demand k t c) :
    t < 8 * k * b := by
  have hbound := trace_log_bound hit demand k b hk hM O hcover hsize ht
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  have hlog : 4 / 7 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hcoef : 0 < Real.log 2 - 1 / 2 := by linarith
  by_contra hn
  have hnat : 8 * k * b ≤ t := Nat.le_of_not_gt hn
  have hreal : (8 : ℝ) * k * b ≤ t := by exact_mod_cast hnat
  have hmul := mul_le_mul_of_nonneg_right hreal hcoef.le
  have hpos : 0 < ((k : ℝ) * b) * (7 * Real.log 2 - 4) :=
    mul_pos (mul_pos hkR hbR) (by linarith)
  nlinarith

end SmallCover
