import SmallCover.Draft.Size
import SmallCover.Draft.DiscoReduction

/-! Black-box implications for exact-side approximation. The oracle is
given the reciprocal of its count tolerance. The comparison itself and
the finite reduction are executable. This file does not assume a
particular cost model or a complexity-class separation. -/
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1100000

open Gadgets
variable {m k : ℕ}

/-- An accepted count must be feasible even as a box cover. For
quality, comparison to every connected polygonal benchmark suffices. -/
def CountGuarantee (P : Set Plane) (K c : ℕ) :=
  HasBoxes 1 P c ∧ ∀ L, unitCover P L → (c:ℝ) ≤ (1+1/(2*K:ℝ))*L

def testCount (input : List (Fin m × Fin m)) (k : ℕ) (oracle : Drawing → ℕ → ℕ) : Bool :=
  let d := reduceGraph input k
  decide (oracle d (2*d.budget) ≤ d.budget)

theorem tolerance_bound (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    0 < 2*(reduceGraph input k).budget ∧
      2*(reduceGraph input k).budget ≤ 2*(120*k+41)^2 := by
  rw [reduceGraph,compiler_budget]
  have := budget_pos (show 0 < k by omega)
  have := budget k
  omega

theorem oracle_decides (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    (oracle : Drawing → ℕ → ℕ)
    (correct : ∀ (d : Drawing) (r : ℕ), polygon d.region → 0 < d.budget → r = 2*d.budget →
      CountGuarantee d.region d.budget (oracle d r)) :
    testCount input k oracle = true ↔ finiteClique input.toFinset k := by
  let d := reduceGraph input k
  obtain ⟨_,_,poly,yes,box⟩ := executable_reduction input hk
  have pos : 0 < d.budget := by have := (tolerance_bound input hk).1; unfold d; omega
  obtain ⟨feasible,quality⟩ := correct d (2*d.budget) poly pos rfl
  rw [testCount,decide_eq_true_eq]
  constructor
  · intro g
    exact box.mp ⟨_,g,feasible⟩
  intro c
  obtain ⟨L,hL,g⟩ := yes.mpr c
  by_contra bad
  have lt : d.budget < oracle d (2*d.budget) := lt_of_not_ge bad
  exact bad ((exact_side_decision pos (le_trans hL lt.le) (quality L g)).mpr hL)

theorem cut_count_decides {G : ℤ → ℤ → Prop} {n : ℕ}
    (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) (c : ℕ)
    (feas : HasBoxes 1 (cutOutput G m k a b t) c)
    (approx : ∀ L, discoPartition 1 (cutOutput G m k a b t) L →
      (c:ℝ) ≤ (1+1/(2*(blocks k).card:ℝ))*L) :
    c ≤ (blocks k).card ↔ Clique G m k := by
  constructor
  · intro h
    exact (unit_slits hm hk ir a b t).mp ⟨c,h,feas⟩
  intro g
  obtain ⟨L,hL,w⟩ := (cut_equivalence hm hk ir a b t).2.mpr g
  by_contra bad
  have lt := lt_of_not_ge bad
  exact bad ((exact_side_decision (budget_pos hk) (le_trans hL lt.le) (approx L w)).mpr hL)

end SmallCover.Draft.Mesh
