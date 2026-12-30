import SmallCover.Imports

/-!
# The continuous demand set and finite candidate family

`Point` is arbitrary: no finiteness or discretization of the demand universe
is assumed. Candidates may be distinct encodings of the same geometric set.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

variable {Point Candidate : Type*} [Fintype Candidate]

def Covers (hit : Candidate → Point → Prop) (demand : Set Point)
    (S : Finset Candidate) : Prop :=
  ∀ x ∈ demand, ∃ f ∈ S, hit f x

def weight (c : Candidate → ℕ) (f : Candidate) : ℝ := (2 : ℝ) ^ c f

def mass (c : Candidate → ℕ) : ℝ := ∑ f, weight c f

def hitMass (hit : Candidate → Point → Prop) (c : Candidate → ℕ) (x : Point) : ℝ :=
  ∑ f, if hit f x then weight c f else 0

def bump (hit : Candidate → Point → Prop) (c : Candidate → ℕ) (x : Point)
    (f : Candidate) : ℕ := c f + if hit f x then 1 else 0

def IsNet (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (c : Candidate → ℕ) (S : Finset Candidate) : Prop :=
  ∀ x ∈ demand, mass c ≤ (2 * (k : ℝ)) * hitMass hit c x → ∃ f ∈ S, hit f x

omit [Fintype Candidate] in
theorem weight_pos (c : Candidate → ℕ) (f : Candidate) : 0 < weight c f := by
  exact pow_pos (by norm_num) _

omit [Fintype Candidate] in
theorem weight_one_le (c : Candidate → ℕ) (f : Candidate) : 1 ≤ weight c f := by
  exact one_le_pow₀ (by norm_num)

theorem weight_le_mass (c : Candidate → ℕ) (f : Candidate) : weight c f ≤ mass c := by
  exact Finset.single_le_sum (fun g _ => (weight_pos c g).le) (Finset.mem_univ f)

theorem mass_pos [Nonempty Candidate] (c : Candidate → ℕ) : 0 < mass c := by
  exact lt_of_lt_of_le (weight_pos c (Classical.arbitrary Candidate))
    (weight_le_mass c _)

theorem mass_one_le [Nonempty Candidate] (c : Candidate → ℕ) : 1 ≤ mass c := by
  exact (weight_one_le c (Classical.arbitrary Candidate)).trans (weight_le_mass c _)

theorem mass_zero : mass (fun _ : Candidate => 0) = (Fintype.card Candidate : ℝ) := by
  simp [mass, weight]

theorem hitMass_nonneg (hit : Candidate → Point → Prop) (c : Candidate → ℕ)
    (x : Point) : 0 ≤ hitMass hit c x := by
  exact Finset.sum_nonneg fun f _ => by
    split_ifs
    · exact (weight_pos c f).le
    · rfl

omit [Fintype Candidate] in
theorem weight_bump (hit : Candidate → Point → Prop) (c : Candidate → ℕ)
    (x : Point) (f : Candidate) :
    weight (bump hit c x) f = weight c f + if hit f x then weight c f else 0 := by
  by_cases h : hit f x
  · simp [weight, bump, h, pow_succ]; ring
  · simp [weight, bump, h]

theorem mass_bump (hit : Candidate → Point → Prop) (c : Candidate → ℕ) (x : Point) :
    mass (bump hit c x) = mass c + hitMass hit c x := by
  simp only [mass, weight_bump, Finset.sum_add_distrib, hitMass]

theorem net_missed_is_light (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (c : Candidate → ℕ) (S : Finset Candidate)
    (hnet : IsNet hit demand k c S) (x : Point) (hx : x ∈ demand)
    (hmiss : ¬ ∃ f ∈ S, hit f x) :
    (2 * (k : ℝ)) * hitMass hit c x < mass c := by
  exact lt_of_not_ge fun h => hmiss (hnet x hx h)

/-- Each constructor is a verified, accepted update, not a sampling attempt. -/
inductive LightTrace (hit : Candidate → Point → Prop) (demand : Set Point) (k : ℕ) :
    ℕ → (Candidate → ℕ) → Prop
  | zero : LightTrace hit demand k 0 (fun _ => 0)
  | step {t : ℕ} {c : Candidate → ℕ} (prior : LightTrace hit demand k t c)
      (x : Point) (hx : x ∈ demand)
      (light : (2 * (k : ℝ)) * hitMass hit c x ≤ mass c) :
      LightTrace hit demand k (t + 1) (bump hit c x)

end SmallCover
