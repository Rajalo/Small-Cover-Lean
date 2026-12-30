import SmallCover.Basic

/-!
# Exact arithmetic for bounded-denominator encodings

These lemmas justify homogenizing inequalities and replacing strict integer
inequalities by a unit gap. They do not implement lattice-point counting.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

theorem strict_integer_gap (a b : ℤ) : a < b ↔ a ≤ b - 1 := by omega

theorem rational_lift {I : Type*} [Fintype I]
    (α p : I → ℚ) (β q : ℚ) (hq : 0 < q) :
    (∑ i, α i * (p i / q)) < β ↔ (∑ i, α i * p i) < β * q := by
  have he : (∑ i, α i * (p i / q)) = (∑ i, α i * p i) / q := by
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  rw [he, div_lt_iff₀ hq]

theorem integer_lift_strict {I : Type*} [Fintype I]
    (α p : I → ℤ) (β q : ℤ) (hq : 0 < q) :
    (∑ i, (α i : ℚ) * ((p i : ℚ) / (q : ℚ))) < (β : ℚ) ↔
      (∑ i, α i * p i) ≤ β * q - 1 := by
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  rw [rational_lift _ _ _ _ hqQ]
  have he : ((∑ i, (α i : ℚ) * (p i : ℚ)) < (β : ℚ) * (q : ℚ)) ↔
      (∑ i, α i * p i) < β * q := by norm_cast
  rw [he, strict_integer_gap]

theorem integer_lift_weak {I : Type*} [Fintype I]
    (α p : I → ℤ) (β q : ℤ) (hq : 0 < q) :
    (∑ i, (α i : ℚ) * ((p i : ℚ) / (q : ℚ))) ≤ (β : ℚ) ↔
      (∑ i, α i * p i) ≤ β * q := by
  have hqQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast hq
  have he : (∑ i, (α i : ℚ) * ((p i : ℚ) / (q : ℚ))) =
      (∑ i, (α i : ℚ) * (p i : ℚ)) / (q : ℚ) := by
    simp only [div_eq_mul_inv, ← mul_assoc, Finset.sum_mul]
  rw [he, div_le_iff₀ hqQ]
  norm_cast

/-- The elementary coarse bound used for all positive denominators at most H. -/
theorem candidate_count_bound (K H : ℕ) (hH : 1 ≤ H) :
    K * H * (2 * H + 1) ^ 3 ≤ 27 * K * H ^ 4 := by
  have hbase : 2 * H + 1 ≤ 3 * H := by omega
  have hp := Nat.pow_le_pow_left hbase 3
  calc
    K * H * (2 * H + 1) ^ 3 ≤ K * H * (3 * H) ^ 3 :=
      Nat.mul_le_mul_left _ hp
    _ = 27 * K * H ^ 4 := by ring

/-- Coarse numerator box; each valid p/q in [-1,1]^3 lies in this box.
The first integer is q. Encodings of equal rationals are not identified. -/
def rawEncodings (H : ℕ) : Finset (ℤ × ℤ × ℤ × ℤ) :=
  (Finset.Icc 1 (H : ℤ)).product
    ((Finset.Icc (-(H : ℤ)) (H : ℤ)).product
      ((Finset.Icc (-(H : ℤ)) (H : ℤ)).product
        (Finset.Icc (-(H : ℤ)) (H : ℤ))))

theorem rawEncodings_card (H : ℕ) :
    (rawEncodings H).card = H * (2 * H + 1) ^ 3 := by
  have hq : (Finset.Icc (1 : ℤ) (H : ℤ)).card = H := by
    simp [Int.card_Icc]
  have hp : (Finset.Icc (-(H : ℤ)) (H : ℤ)).card = 2 * H + 1 := by
    rw [Int.card_Icc]
    have he : (H : ℤ) + 1 - -(H : ℤ) = ((2 * H + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, Int.toNat_natCast]
  simp only [rawEncodings, Finset.product_eq_sprod, Finset.card_product, hq, hp]
  ring

/-- Adding K possible component labels gives the claimed coarse cardinal bound. -/
theorem labeled_encodings_card_le (K H : ℕ) (hH : 1 ≤ H) :
    ((rawEncodings H).product (Finset.range K)).card ≤ 27 * K * H ^ 4 := by
  simp only [Finset.product_eq_sprod, Finset.card_product, rawEncodings_card, Finset.card_range]
  calc
    H * (2 * H + 1) ^ 3 * K = K * H * (2 * H + 1) ^ 3 := by ring
    _ ≤ 27 * K * H ^ 4 := candidate_count_bound K H hH

end SmallCover
