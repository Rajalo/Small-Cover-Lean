import SmallCover.WordRamBounds

/-! Exact state weights can be held in polynomially many bits. Word-RAM input
does not make the exponentially large denominator cap or total weight fit in
one machine word. These size bounds support multiword arithmetic. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {Point Candidate : Type*} [Fintype Candidate]

theorem lightTrace_exponent_le (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) {t : ℕ} {c : Candidate → ℕ} (h : LightTrace hit demand k t c) :
    ∀ f, c f ≤ t := by
  induction h with
  | zero => simp
  | @step t c prior x hx light ih =>
    intro f
    simp only [bump]
    split_ifs <;> have hf := ih f <;> omega

def integerWeightMass (c : Candidate → ℕ) : ℕ := ∑ f, 2^(c f)

theorem integerWeightMass_cast (c : Candidate → ℕ) : (integerWeightMass c : ℝ) = mass c := by
  simp [integerWeightMass,mass,weight]

theorem integerWeightMass_le (c : Candidate → ℕ) (t B : ℕ)
    (hc : ∀ f, c f ≤ t) (hM : Fintype.card Candidate ≤ 2^B) :
    integerWeightMass c ≤ 2^(B+t) := by
  calc
    _ ≤ ∑ _f : Candidate, 2^t :=
      Finset.sum_le_sum fun f _ => Nat.pow_le_pow_right (by decide) (hc f)
    _ = Fintype.card Candidate * 2^t := by simp
    _ ≤ 2^B*2^t := Nat.mul_le_mul_right _ hM
    _ = _ := (pow_add _ _ _).symm

theorem ram_weight_bits [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (n z bits v p c k : ℕ) (hk : 0 < k)
    (hn : n ≤ (v+1)^3) (hz : z ≤ 27*p) (hb : bits ≤ ramPlaneBits v p c)
    (hM : Fintype.card Candidate ≤ 2 ^ codeCountExponent n z bits)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    {t : ℕ} {exponents : Candidate → ℕ} (ht : LightTrace hit demand k t exponents) :
    integerWeightMass exponents < 2^((8*k+1)*ramCodePolynomial v p c+1) := by
  have hstate := integerWeightMass_le exponents t (codeCountExponent n z bits)
    (lightTrace_exponent_le hit demand k ht) hM
  have htime := ram_trace_length hit demand n z bits v p c k hk hn hz hb hM O hcover hsize ht
  have hB := codeCountExponent_le_ramPolynomial n z bits v p c hn hz hb
  have he : codeCountExponent n z bits + t < (8*k+1)*ramCodePolynomial v p c+1 := by
    nlinarith
  exact hstate.trans_lt ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr he)

end SmallCover
