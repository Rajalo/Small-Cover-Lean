import SmallCover.Imports
import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Data.Nat.Choose.Bounds

/-! Polynomial counts for realized affine sign patterns, including zeros.
The proof uses Sauer--Shelah and linear independence, not a general-position
assumption or a hyperplane-arrangement recurrence. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {J V Param : Type*} [Fintype J] [DecidableEq J]
  [AddCommGroup V] [Module ℝ V]

def positiveTrace (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ)
    (x : Param) : Finset J :=
  Finset.univ.filter (fun j => 0 < F x (v j) + b j)

def positiveFamily (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ) :
    Finset (Finset J) :=
  Finset.univ.filter (fun T => ∃ x, positiveTrace v b F x = T)

omit [DecidableEq J] in
@[simp] theorem mem_positiveTrace (v : J → V) (b : J → ℝ)
    (F : Param → V →ₗ[ℝ] ℝ) (x : Param) (j : J) :
    j ∈ positiveTrace v b F x ↔ 0 < F x (v j) + b j := by
  simp [positiveTrace]

omit [DecidableEq J] in
@[simp] theorem mem_positiveFamily (v : J → V) (b : J → ℝ)
    (F : Param → V →ₗ[ℝ] ℝ) (T : Finset J) :
    T ∈ positiveFamily v b F ↔ ∃ x, positiveTrace v b F x = T := by
  simp [positiveFamily]

/-- Shattering forces linear independence of the normals, even with arbitrary
fixed offsets and a restricted parameter set. -/
theorem shattered_normals_independent (v : J → V) (b : J → ℝ)
    (F : Param → V →ₗ[ℝ] ℝ) (S : Finset J)
    (hS : (positiveFamily v b F).Shatters S) :
    LinearIndependent ℝ (fun j : S => v j.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have realize (p : S → Prop) : ∃ x, ∀ j : S,
      (0 < F x (v j.val) + b j.val ↔ p j) := by
    let T := S.attach.filter p
    obtain ⟨U, hU, he⟩ := hS (t := T.image Subtype.val) (by
      intro j hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hj
      exact i.property)
    obtain ⟨x, rfl⟩ := (mem_positiveFamily v b F U).mp hU
    refine ⟨x, fun j => ?_⟩
    have hj := Finset.ext_iff.mp he j.val
    simpa [T, j.property] using hj
  obtain ⟨xp, hp⟩ := realize (fun j => 0 < c j)
  obtain ⟨xm, hm⟩ := realize (fun j => c j < 0)
  let d : S → ℝ := fun j =>
    c j * ((F xp (v j.val) + b j.val) - (F xm (v j.val) + b j.val))
  have hd (j : S) : 0 ≤ d j := by
    rcases lt_trichotomy (c j) 0 with hn | hz | hp'
    · have h1 : F xp (v j.val) + b j.val ≤ 0 := le_of_not_gt (by
        intro h; have := (hp j).mp h; linarith)
      have h2 := (hm j).mpr hn
      dsimp [d]
      exact le_of_lt (mul_pos_of_neg_of_neg hn (sub_neg.mpr (lt_of_le_of_lt h1 h2)))
    · simp [d, hz]
    · have h1 := (hp j).mpr hp'
      have h2 : F xm (v j.val) + b j.val ≤ 0 := le_of_not_gt (by
        intro h; have := (hm j).mp h; linarith)
      dsimp [d]
      exact le_of_lt (mul_pos hp' (sub_pos.mpr (lt_of_le_of_lt h2 h1)))
  have hsum : ∑ j, d j = 0 := by
    have hxp := congrArg (F xp) hc
    have hxm := congrArg (F xm) hc
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at hxp hxm
    simp only [d, add_sub_add_right_eq_sub, mul_sub, Finset.sum_sub_distrib]
    rw [hxp, hxm, sub_self]
  intro j
  have hz : d j = 0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hd i)).mp hsum j
    (Finset.mem_univ _)
  rcases lt_trichotomy (c j) 0 with hn | he | hp'
  · have h1 : F xp (v j.val) + b j.val ≤ 0 := le_of_not_gt (by
      intro h; have := (hp j).mp h; linarith)
    have h2 := (hm j).mpr hn
    have : 0 < d j := mul_pos_of_neg_of_neg hn (sub_neg.mpr (lt_of_le_of_lt h1 h2))
    linarith
  · exact he
  · have h1 := (hp j).mpr hp'
    have h2 : F xm (v j.val) + b j.val ≤ 0 := le_of_not_gt (by
      intro h; have := (hm j).mp h; linarith)
    have : 0 < d j := mul_pos hp' (sub_pos.mpr (lt_of_le_of_lt h2 h1))
    linarith

theorem positiveFamily_vcDim_le [Module.Finite ℝ V]
    (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ) :
    (positiveFamily v b F).vcDim ≤ Module.finrank ℝ V := by
  apply Finset.sup_le
  intro S hS
  have h := (shattered_normals_independent v b F S (Finset.mem_shatterer.mp hS)).fintype_card_le_finrank
  simpa using h

/-- A deliberately coarse polynomial version of Sauer--Shelah. -/
theorem positiveFamily_card_le [Module.Finite ℝ V]
    (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ)
    (d : ℕ) (hd : Module.finrank ℝ V ≤ d) :
    (positiveFamily v b F).card ≤ (d + 1) * (Fintype.card J + 1) ^ d := by
  have hvc := (positiveFamily_vcDim_le v b F).trans hd
  calc
    _ ≤ (positiveFamily v b F).shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic (positiveFamily v b F).vcDim,
        (Fintype.card J).choose k := Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic d, (Fintype.card J).choose k := by
      exact Finset.sum_le_sum_of_subset (Finset.Iic_subset_Iic.mpr hvc)
    _ ≤ ∑ _k ∈ Finset.Iic d, (Fintype.card J + 1) ^ d := by
      apply Finset.sum_le_sum
      intro k hk
      calc
        _ ≤ (Fintype.card J) ^ k := Nat.choose_le_pow _ _
        _ ≤ (Fintype.card J + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ _) _
        _ ≤ (Fintype.card J + 1) ^ d := Nat.pow_le_pow_right (by omega) (Finset.mem_Iic.mp hk)
    _ = _ := by simp

/-- Three-way signs retain the faces on which affine forms vanish. -/
inductive AffineSign where
  | negative | zero | positive
  deriving DecidableEq, Fintype

def AffineSign.holds : AffineSign → ℝ → Prop
  | .negative, r => r < 0
  | .zero, r => r = 0
  | .positive, r => 0 < r

def affineSign (r : ℝ) : AffineSign :=
  if r < 0 then .negative else if r = 0 then .zero else .positive

@[simp] theorem affineSign_holds (r : ℝ) : (affineSign r).holds r := by
  unfold affineSign
  split_ifs with hn hz
  · exact hn
  · exact hz
  · exact lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hz)

theorem AffineSign.holds_unique {s t : AffineSign} {r : ℝ}
    (hs : s.holds r) (ht : t.holds r) : s = t := by
  cases s <;> cases t <;> simp_all [AffineSign.holds] <;> linarith

@[simp] theorem AffineSign.holds_iff (s : AffineSign) (r : ℝ) :
    s.holds r ↔ affineSign r = s :=
  ⟨fun h => AffineSign.holds_unique (affineSign_holds r) h,
    fun h => h ▸ affineSign_holds r⟩

def signFamily (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ) :
    Finset (J → AffineSign) :=
  Finset.univ.filter (fun σ => ∃ x, ∀ j, (σ j).holds (F x (v j) + b j))

def signEncoding (σ : J → AffineSign) : Finset (J × Bool) :=
  Finset.univ.filter (fun j => if j.2 then σ j.1 = .positive else σ j.1 = .negative)

omit [DecidableEq J] in
theorem signEncoding_injective : Function.Injective (@signEncoding J _) := by
  intro σ τ h
  funext j
  have hp := Finset.ext_iff.mp h (j, true)
  have hn := Finset.ext_iff.mp h (j, false)
  simp only [signEncoding, Finset.mem_filter, Finset.mem_univ, true_and,
    if_true, Bool.false_eq_true, if_false] at hp hn
  cases hσ : σ j <;> cases hτ : τ j <;> simp_all

/-- Doubling each normal encodes all three signs by strict positivity tests. -/
theorem signFamily_card_le [Module.Finite ℝ V]
    (v : J → V) (b : J → ℝ) (F : Param → V →ₗ[ℝ] ℝ)
    (d : ℕ) (hd : Module.finrank ℝ V ≤ d) :
    (signFamily v b F).card ≤ (d + 1) * (2 * Fintype.card J + 1) ^ d := by
  let w : J × Bool → V := fun j => if j.2 then v j.1 else -v j.1
  let a : J × Bool → ℝ := fun j => if j.2 then b j.1 else -b j.1
  have hmap : ∀ σ ∈ signFamily v b F, signEncoding σ ∈ positiveFamily w a F := by
    intro σ hσ
    obtain ⟨_, x, hx⟩ := Finset.mem_filter.mp hσ
    apply (mem_positiveFamily w a F _).mpr
    refine ⟨x, ?_⟩
    ext ⟨j, bit⟩
    have hj := hx j
    cases bit <;> cases hs : σ j <;>
      simp_all [positiveTrace, signEncoding, w, a, AffineSign.holds] <;> linarith
  calc
    _ ≤ (positiveFamily w a F).card :=
      Finset.card_le_card_of_injOn signEncoding hmap (signEncoding_injective.injOn)
    _ ≤ (d + 1) * (Fintype.card (J × Bool) + 1) ^ d := positiveFamily_card_le w a F d hd
    _ = _ := by simp [Nat.mul_comm]

end SmallCover
