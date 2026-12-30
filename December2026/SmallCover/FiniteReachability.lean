import SmallCover.CellIncidence

/-! Executable finite undirected reachability. N expansion rounds suffice on
N vertices; the proof does not enumerate walks or paths. -/
open scoped BigOperators

namespace SmallCover

variable {C : Type*} [Fintype C] [DecidableEq C]

def reachExpand (R : C → C → Prop) [DecidableRel R] (S : Finset C) : Finset C :=
  S ∪ Finset.univ.filter (fun v => ∃ u ∈ S, R u v ∨ R v u)

def finiteReach (R : C → C → Prop) [DecidableRel R] (start : C) : ℕ → Finset C
  | 0 => {start}
  | k+1 => reachExpand R (finiteReach R start k)

theorem reachExpand_subset (R : C → C → Prop) [DecidableRel R] (S : Finset C) :
    S ⊆ reachExpand R S := Finset.subset_union_left

theorem finiteReach_start (R : C → C → Prop) [DecidableRel R] (start : C) (k : ℕ) :
    start ∈ finiteReach R start k := by
  induction k with
  | zero => exact Finset.mem_singleton_self _
  | succ k ih => exact reachExpand_subset R _ ih

theorem finiteReach_stable_or_card (R : C → C → Prop) [DecidableRel R] (start : C) (k : ℕ) :
    reachExpand R (finiteReach R start k) = finiteReach R start k ∨
      k+1 ≤ (finiteReach R start k).card := by
  induction k with
  | zero => exact Or.inr (by simp [finiteReach])
  | succ k ih =>
    rcases ih with he | hc
    · left
      change reachExpand R (reachExpand R (finiteReach R start k)) =
        reachExpand R (finiteReach R start k)
      simp only [he]
    · by_cases he : reachExpand R (finiteReach R start k) = finiteReach R start k
      · left
        change reachExpand R (reachExpand R (finiteReach R start k)) =
          reachExpand R (finiteReach R start k)
        simp only [he]
      · right
        have hs : finiteReach R start k ⊂ reachExpand R (finiteReach R start k) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨reachExpand_subset R _,Ne.symm he⟩
        have hlt := Finset.card_lt_card hs
        change k+1+1 ≤ (reachExpand R (finiteReach R start k)).card
        omega

theorem finiteReach_stable (R : C → C → Prop) [DecidableRel R] (start : C) :
    reachExpand R (finiteReach R start (Fintype.card C)) =
      finiteReach R start (Fintype.card C) := by
  rcases finiteReach_stable_or_card R start (Fintype.card C) with h | h
  · exact h
  · have hc := Finset.card_le_univ (finiteReach R start (Fintype.card C))
    omega

theorem finiteReach_sound (R : C → C → Prop) [DecidableRel R] (start : C)
    (k : ℕ) {v : C} (hv : v ∈ finiteReach R start k) : Relation.EqvGen R start v := by
  induction k generalizing v with
  | zero =>
    have he := Finset.mem_singleton.mp hv
    subst v
    exact Relation.EqvGen.refl _
  | succ k ih =>
    rcases Finset.mem_union.mp hv with h | h
    · exact ih h
    · obtain ⟨_,u,hu,hr⟩ := Finset.mem_filter.mp h
      apply Relation.EqvGen.trans _ _ _ (ih hu)
      rcases hr with h | h
      · exact Relation.EqvGen.rel _ _ h
      · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h)

theorem finiteReach_complete (R : C → C → Prop) [DecidableRel R] (start : C)
    {v : C} (hv : Relation.EqvGen R start v) :
    v ∈ finiteReach R start (Fintype.card C) := by
  let S := finiteReach R start (Fintype.card C)
  have he : reachExpand R S = S := finiteReach_stable R start
  have step {u w : C} (h : R u w) : u ∈ S ↔ w ∈ S := by
    constructor <;> intro hm
    · rw [← he]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,u,hm,Or.inl h⟩)
    · rw [← he]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,w,hm,Or.inr h⟩)
  have transport {u w : C} (h : Relation.EqvGen R u w) : u ∈ S ↔ w ∈ S := by
    induction h with
    | rel u w h => exact step h
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (transport hv).mp (finiteReach_start R start _)

theorem finiteReach_iff (R : C → C → Prop) [DecidableRel R] (start v : C) :
    v ∈ finiteReach R start (Fintype.card C) ↔ Relation.EqvGen R start v :=
  ⟨finiteReach_sound R start _,finiteReach_complete R start⟩

def reachRelationChecks (R : C → C → Prop) [DecidableRel R] (start : C) : ℕ :=
  ∑ k ∈ Finset.range (Fintype.card C),
    2 * Fintype.card C * (finiteReach R start k).card

theorem reachRelationChecks_le (R : C → C → Prop) [DecidableRel R] (start : C) :
    reachRelationChecks R start ≤ 2 * (Fintype.card C)^3 := by
  unfold reachRelationChecks
  calc
    _ ≤ ∑ _k ∈ Finset.range (Fintype.card C), 2 * Fintype.card C * Fintype.card C := by
      apply Finset.sum_le_sum
      intro k _
      exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)
    _ = _ := by simp; ring

end SmallCover
