import SmallCover.GlobalGridFamily
import SmallCover.RandomizedSearch
import Mathlib.Data.Nat.Log

/-! The constant-description rational input model. Each coordinate numerator
and denominator has at most c*ceil(log2(v+p+2)) bits, for a fixed constant c.
This covers a constant number of words of width Theta(log(v+p+2)); fixed
constants in the physical word width are absorbed in c.
The factor 9 and additive 3 are the bound for planes through three rational
vertices. Intermediate code integers are allowed multiple words.

This module bounds the existing update and expected-trial analysis by explicit
polynomials. It does not implement the remaining sampling/counting oracles. -/
noncomputable section
open scoped BigOperators Topology

namespace SmallCover

def ramWordWidth (v p : ℕ) : ℕ := Nat.clog 2 (v+p+2)

def ramPlaneBits (v p c : ℕ) : ℕ := 9*(c*ramWordWidth v p)+3

def codeCountExponent (n z bits : ℕ) : ℕ :=
  z + (10+3*(n+7)+4*localCandidateExponent n (localBudget n) bits)

/-- This is an explicit polynomial in v,p,c: only addition, multiplication,
and fixed natural powers occur after expanding the definitions. -/
def ramCodePolynomial (v p c : ℕ) : ℕ :=
  codeCountExponent ((v+1)^3) (27*p) (9*(c*(v+p+2))+3)

/-- Uniform trial bound for any local cover budget at most localBudget n. -/
def ramTrialPolynomial (v p c : ℕ) : ℕ :=
  16*localBudget ((v+1)^3)*ramCodePolynomial v p c

theorem ramWordWidth_pos (v p : ℕ) : 0 < ramWordWidth v p :=
  Nat.clog_pos (by decide) (by omega)

theorem ramWordWidth_le (v p : ℕ) : ramWordWidth v p ≤ v+p+2 :=
  (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp (Nat.lt_two_pow_self (n := v+p+2)).le

theorem codeCountExponent_pos (n z bits : ℕ) : 0 < codeCountExponent n z bits := by
  unfold codeCountExponent
  omega

theorem codeCountExponent_mono {n n' z z' bits bits' : ℕ}
    (hn : n ≤ n') (hz : z ≤ z') (hb : bits ≤ bits') :
    codeCountExponent n z bits ≤ codeCountExponent n' z' bits' := by
  unfold codeCountExponent localCandidateExponent localBudget eventRealizationExponent
  gcongr

theorem codeCountExponent_le_ramPolynomial (n z bits v p c : ℕ)
    (hn : n ≤ (v+1)^3) (hz : z ≤ 27*p) (hb : bits ≤ ramPlaneBits v p c) :
    codeCountExponent n z bits ≤ ramCodePolynomial v p c := by
  apply codeCountExponent_mono hn hz
  apply hb.trans
  unfold ramPlaneBits
  gcongr
  exact ramWordWidth_le v p

theorem globalGridCandidate_card_ram {J : Type*} [Fintype J] [DecidableEq J]
    (A : Matrix J (Fin 3) ℤ) (b : J → ℤ) (f : J → Point3 →L[ℝ] ℝ)
    (P : Set Point3) (bits : ℕ) (Z : Finset Grid3) (v p c : ℕ)
    (hn : Fintype.card J ≤ (v+1)^3) (hz : Z.card ≤ 27*p)
    (hb : bits ≤ ramPlaneBits v p c) :
    Fintype.card (GlobalGridCandidate A b f P (candidateDenominator (Fintype.card J) bits) Z) ≤
      2 ^ ramCodePolynomial v p c := by
  apply (globalGridCandidate_card_bound A b f P bits Z).trans
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact codeCountExponent_le_ramPolynomial _ _ _ _ _ _ hn hz hb

variable {Point Candidate : Type*} [Fintype Candidate] [Nonempty Candidate]

theorem ram_trace_length (hit : Candidate → Point → Prop) (demand : Set Point)
    (n z bits v p c k : ℕ) (hk : 0 < k)
    (hn : n ≤ (v+1)^3) (hz : z ≤ 27*p) (hb : bits ≤ ramPlaneBits v p c)
    (hM : Fintype.card Candidate ≤ 2 ^ codeCountExponent n z bits)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    {t : ℕ} {exponents : Candidate → ℕ} (ht : LightTrace hit demand k t exponents) :
    t < 8*k*ramCodePolynomial v p c := by
  apply (trace_length_lt_cap hit demand k (codeCountExponent n z bits) hk
    (codeCountExponent_pos n z bits) hM O hcover hsize ht).trans_le
  exact Nat.mul_le_mul_left _ (codeCountExponent_le_ramPolynomial n z bits v p c hn hz hb)

/-- The tail sum bounds all random trials, including rejected samples. The
second conclusion rules out reaching the cutoff without a certified cover. -/
theorem ram_search_guarantee (hit : Candidate → Point → Prop) (demand : Set Point)
    (C n z bits v p c k : ℕ) (hC : 0 < C) (hk : 0 < k)
    (hn : n ≤ (v+1)^3) (hz : z ≤ 27*p) (hb : bits ≤ ramPlaneBits v p c)
    (hM : Fintype.card Candidate ≤ 2 ^ codeCountExponent n z bits)
    (htrace : CubicTraceBound hit demand C n)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    (verify : SampleVerifier hit demand (netSize C n k)) :
    (∑' t, FiniteProbability.survival samplingDraw
      (samplingNext hit demand k (netSize C n k) verify)
      (samplingRank (8*k*codeCountExponent n z bits)) t
      (initialSamplingState hit demand k (netSize C n k))) ≤
        16*k*(ramCodePolynomial v p c : ℝ) ∧
    ∀ state : SamplingState hit demand k (netSize C n k),
      samplingRank (8*k*codeCountExponent n z bits) state = 0 →
      ∃ result : CoverResult hit demand (netSize C n k), state = .inl result := by
  constructor
  · apply (randomized_search_expected_trials hit demand C n k (codeCountExponent n z bits)
      hC hk htrace verify).1.trans
    have he : (codeCountExponent n z bits : ℝ) ≤ ramCodePolynomial v p c := by
      exact_mod_cast codeCountExponent_le_ramPolynomial n z bits v p c hn hz hb
    gcongr
  · exact samplingRank_zero_is_cover hit demand k (codeCountExponent n z bits)
      (netSize C n k) hk (codeCountExponent_pos n z bits) hM O hcover hsize

theorem ram_local_expected_trials (hit : Candidate → Point → Prop) (demand : Set Point)
    (C n z bits v p c k : ℕ) (hC : 0 < C) (hk : 0 < k)
    (hbudget : k ≤ localBudget n)
    (hn : n ≤ (v+1)^3) (hz : z ≤ 27*p) (hb : bits ≤ ramPlaneBits v p c)
    (hM : Fintype.card Candidate ≤ 2 ^ codeCountExponent n z bits)
    (htrace : CubicTraceBound hit demand C n)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    (verify : SampleVerifier hit demand (netSize C n k)) :
    (∑' t, FiniteProbability.survival samplingDraw
      (samplingNext hit demand k (netSize C n k) verify)
      (samplingRank (8*k*codeCountExponent n z bits)) t
      (initialSamplingState hit demand k (netSize C n k))) ≤
        (ramTrialPolynomial v p c : ℝ) := by
  apply (ram_search_guarantee hit demand C n z bits v p c k hC hk
    hn hz hb hM htrace O hcover hsize verify).1.trans
  have hkn : k ≤ localBudget ((v+1)^3) := by
    apply hbudget.trans
    unfold localBudget
    gcongr
  have hkr : (k : ℝ) ≤ localBudget ((v+1)^3) := by exact_mod_cast hkn
  simp only [ramTrialPolynomial,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hkr (by norm_num)) (Nat.cast_nonneg _)

end SmallCover
