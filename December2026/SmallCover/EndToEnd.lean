import SmallCover.NetReduction
import SmallCover.Localization

/-!
# Conditional logarithmic approximation theorem

The word "conditional" is essential. The theorem takes as arguments the
finite-candidate reduction, local net existence, and geometric charging data.
It does not prove that rational polyhedra provide these data, nor does an
existence theorem establish polynomial running time.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

/-- An explicit logarithmic size factor; n = 0 is harmless. -/
def logFactor (n : ℕ) : ℕ := Nat.log2 (n + 2) + 1

theorem conditional_logarithmic_cover
    {Cell Point Candidate : Type*}
    [Fintype Cell] [Fintype Candidate] [DecidableEq Candidate] [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (localDemand : Cell → Set Point)
    (n A b opt : ℕ) (k : Cell → ℕ)
    (hk : ∀ d, 0 < k d) (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Cell → Finset Candidate)
    (hcover : ∀ d, Covers hit (localDemand d) (O d))
    (hsize : ∀ d, (O d).card ≤ k d)
    (hregions : ∀ x ∈ demand, ∃ d, x ∈ localDemand d)
    (hcharge : (∑ d, k d) ≤ 27 * opt)
    (netOracle : ∀ d (c : Candidate → ℕ),
      ∃ S : Finset Candidate, S.card ≤ A * k d * logFactor n ∧
        IsNet hit (localDemand d) (k d) c S) :
    ∃ S : Finset Candidate,
      Covers hit demand S ∧ S.card ≤ 27 * A * logFactor n * opt := by
  have hlocal (d : Cell) : ∃ S : Finset Candidate,
      S.card ≤ A * k d * logFactor n ∧ Covers hit (localDemand d) S :=
    cover_exists_of_net_oracle hit (localDemand d) (k d) b
      (A * k d * logFactor n) (hk d) hb hM (O d) (hcover d) (hsize d) (netOracle d)
  let S : Cell → Finset Candidate := fun d => Classical.choose (hlocal d)
  have hsmall (d : Cell) : (S d).card ≤ A * k d * logFactor n :=
    (Classical.choose_spec (hlocal d)).1
  have hcovered (d : Cell) : Covers hit (localDemand d) (S d) :=
    (Classical.choose_spec (hlocal d)).2
  refine ⟨unionCover S, unionCover_covers hit demand localDemand S hregions hcovered, ?_⟩
  calc
    (unionCover S).card ≤ ∑ d, (S d).card := unionCover_card_le S
    _ ≤ ∑ d, A * k d * logFactor n := Finset.sum_le_sum fun d _ => hsmall d
    _ = (A * logFactor n) * (∑ d, k d) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      ring
    _ ≤ (A * logFactor n) * (27 * opt) := Nat.mul_le_mul_left _ hcharge
    _ = 27 * A * logFactor n * opt := by ring

end SmallCover
