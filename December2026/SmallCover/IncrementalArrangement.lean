import SmallCover.RationalFeasibility

/-! Incremental enumeration of realized signs. At each insertion only the
three extensions of existing cells are tested; 3^m words are never scanned.
The tested predicates can be the executable rational feasibility decisions. -/
open scoped BigOperators

namespace SmallCover

def incrementalLabels (test : (m : ℕ) → (Fin m → AffineSign) → Bool) :
    (m : ℕ) → Finset (Fin m → AffineSign)
  | 0 => {Fin.elim0}
  | m+1 => ((incrementalLabels test m).biUnion
      (fun σ => Finset.univ.image (Fin.snoc σ))).filter (fun τ => test (m+1) τ = true)

def rationalArrangementLabels (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ) (m : ℕ) :
    Finset (Fin m → AffineSign) :=
  incrementalLabels (fun r => rationalSignFeasible (fun j : Fin r => A j.val)
    (fun j : Fin r => b j.val)) m

theorem incrementalLabels_correct
    (f : ℕ → Point3 →L[ℝ] ℝ) (b : ℕ → ℝ)
    (test : (m : ℕ) → (Fin m → AffineSign) → Bool)
    (htest : ∀ m σ, test m σ = true ↔
      (affineCell (fun j : Fin m => f j.val) (fun j : Fin m => b j.val) σ).Nonempty)
    (m : ℕ) (σ : Fin m → AffineSign) :
    σ ∈ incrementalLabels test m ↔
      (affineCell (fun j : Fin m => f j.val) (fun j : Fin m => b j.val) σ).Nonempty := by
  induction m with
  | zero =>
    constructor
    · intro _
      exact ⟨0, fun j => Fin.elim0 j⟩
    · intro _
      simp only [incrementalLabels, Finset.mem_singleton]
      exact Subsingleton.elim _ _
  | succ m ih =>
    constructor
    · intro h
      exact (htest (m+1) σ).mp (Finset.mem_filter.mp h).2
    · intro h
      apply Finset.mem_filter.mpr
      refine ⟨?_, (htest (m+1) σ).mpr h⟩
      apply Finset.mem_biUnion.mpr
      refine ⟨Fin.init σ, (ih (Fin.init σ)).mpr ?_, ?_⟩
      · obtain ⟨x,hx⟩ := h
        exact ⟨x, fun j => hx j.castSucc⟩
      · exact Finset.mem_image.mpr
          ⟨σ (Fin.last m), Finset.mem_univ _, Fin.snoc_init_self σ⟩

theorem rationalArrangementLabels_correct
    (A : ℕ → Fin 3 → ℚ) (b : ℕ → ℚ)
    (f : ℕ → Point3 →L[ℝ] ℝ)
    (hf : ∀ j k, f j (spatialBasis k) = (A j k : ℝ))
    (m : ℕ) (σ : Fin m → AffineSign) :
    σ ∈ rationalArrangementLabels A b m ↔
      (affineCell (fun j : Fin m => f j.val) (fun j : Fin m => (b j.val : ℝ)) σ).Nonempty := by
  unfold rationalArrangementLabels
  apply incrementalLabels_correct f (fun j => (b j : ℝ))
  intro r τ
  apply rationalSignFeasible_spatial
  funext j k
  exact hf j.val k

theorem incrementalLabels_card_le
    (f : ℕ → Point3 →L[ℝ] ℝ) (b : ℕ → ℝ)
    (test : (m : ℕ) → (Fin m → AffineSign) → Bool)
    (htest : ∀ m σ, test m σ = true ↔
      (affineCell (fun j : Fin m => f j.val) (fun j : Fin m => b j.val) σ).Nonempty)
    (m : ℕ) : (incrementalLabels test m).card ≤ 4 * (2*m+1)^3 := by
  classical
  have he : incrementalLabels test m = signFamily
      (fun j : Fin m => (f j.val).toLinearMap) (fun j : Fin m => b j.val)
      (fun x => Module.Dual.eval ℝ Point3 x) := by
    ext σ
    rw [incrementalLabels_correct f b test htest]
    simp only [signFamily, Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [he]
  have h := realizedAffineCell_card_le (fun j : Fin m => f j.val)
    (fun j : Fin m => b j.val) 3 (by norm_num [Point3, Module.finrank_prod])
  simpa only [RealizedAffineCell, Fintype.card_coe, Fintype.card_fin] using h

/-- Number of feasibility calls in all insertions, counting all three
extensions even if an implementation can discard some sooner. -/
def arrangementFeasibilityCalls
    (test : (m : ℕ) → (Fin m → AffineSign) → Bool) (m : ℕ) : ℕ :=
  ∑ r ∈ Finset.range m, 3 * (incrementalLabels test r).card

theorem arrangementFeasibilityCalls_le
    (f : ℕ → Point3 →L[ℝ] ℝ) (b : ℕ → ℝ)
    (test : (m : ℕ) → (Fin m → AffineSign) → Bool)
    (htest : ∀ m σ, test m σ = true ↔
      (affineCell (fun j : Fin m => f j.val) (fun j : Fin m => b j.val) σ).Nonempty)
    (m : ℕ) : arrangementFeasibilityCalls test m ≤ 12*m*(2*m+1)^3 := by
  unfold arrangementFeasibilityCalls
  calc
    _ ≤ ∑ _r ∈ Finset.range m, 12*(2*m+1)^3 := by
      apply Finset.sum_le_sum
      intro r hr
      have hrm : r ≤ m := (Finset.mem_range.mp hr).le
      calc
        _ ≤ 3*(4*(2*r+1)^3) := Nat.mul_le_mul_left _
          (incrementalLabels_card_le f b test htest r)
        _ ≤ 3*(4*(2*m+1)^3) := by gcongr
        _ = _ := by ring
    _ = _ := by simp; ring

end SmallCover
