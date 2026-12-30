import SmallCover.Draft.SupportExchange

/-! Boundary accounting for a division of a finite support.
Each occurrence of a boundary vertex is counted, including repetitions. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
open Finset Relation
set_option maxHeartbeats 1200000
variable {C : Type*} [DecidableEq C] {A B R : Finset C} {N : Set (Finset C)}
  {G : C → C → Prop} {b n : ℕ}

def Division.boundary (D : Division R G n b) (i : Fin n) := D.part i \ D.inner i
def Division.cost (D : Division R G n b) := ∑ i, (D.boundary i).card

theorem Division.lower (D : Division R G n b) (g : A ⊆ R) :
    A.card ≤ (∑ i, (D.inner i ∩ A).card) + D.cost := by
  let f := fun i => (D.inner i ∩ A) ∪ D.boundary i
  have sub : A ⊆ univ.biUnion f := by
    intro a ha
    obtain ⟨i,hi⟩ := D.cover _ (g ha)
    refine mem_biUnion.mpr ⟨i,mem_univ i,mem_union.mpr ?_⟩
    by_cases e : a ∈ D.inner i
    · exact .inl (mem_inter.mpr ⟨e,ha⟩)
    · exact .inr (mem_sdiff.mpr ⟨hi,e⟩)
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  rw [Division.cost,← sum_add_distrib]
  exact sum_le_sum fun _ _ => card_union_le _ _

theorem Division.upper (D : Division R G n b) (B : Finset C) :
    (∑ i, (D.part i ∩ B).card) ≤ B.card + D.cost := by
  let f := fun i => D.inner i ∩ B
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint f := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp (D.separate i j ne) (mem_inter.mp ha).1 (mem_inter.mp hb).1
  have sub : univ.biUnion f ⊆ B :=
    biUnion_subset.mpr fun _ _ _ h => (mem_inter.mp h).2
  have bound := card_le_card sub
  rw [card_biUnion dis] at bound
  apply le_trans _ (Nat.add_le_add_right bound D.cost)
  rw [Division.cost,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  apply le_trans _ (card_union_le (f i) (D.boundary i))
  apply card_le_card
  intro a ha
  obtain ⟨u,v⟩ := mem_inter.mp ha
  by_cases e : a ∈ D.inner i
  · exact mem_union.mpr (.inl (mem_inter.mpr ⟨e,v⟩))
  · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨u,e⟩))

theorem boundary_estimate (left : feasible N A) (right : feasible N B)
    (sup : Supports N (changed A B) G) (D : Division (changed A B) G n b)
    (stop : ¬∃ T, Move N b A T) : (A \ B).card ≤ (B \ A).card + 2 * D.cost := by
  have avg : (∑ i, (D.inner i ∩ (A \ B)).card) ≤ (∑ i, (D.part i ∩ (B \ A)).card) :=
    sum_le_sum fun i _ => le_of_not_gt (fun g => stop (profitable left right sup D i g))
  have low := D.lower (A:=A \ B) (fun _ ha => mem_union.mpr (.inl ha))
  have high := D.upper (B \ A)
  omega

theorem exchange_ratio {r s c : ℕ} {γ : ℝ} (pos : 0 < γ) (small : γ ≤ 1)
    (h : r ≤ s + 2*c) (e : 6*(c:ℝ) ≤ γ*(r+s:ℝ)) : (r:ℝ) ≤ (1+γ)*s := by
  have g : (r:ℝ) ≤ s + 2 * (c:ℝ) := by exact_mod_cast h
  have le : γ * (r + (s:ℝ)) ≤ γ * (s + 2 * (c:ℝ) + s) :=
    mul_le_mul_of_nonneg_left (by linarith) pos.le
  nlinarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg (α:=ℝ) c)]

theorem division_exchange {γ : ℝ} (pos : 0 < γ) (small : γ ≤ 1)
    (left : feasible N A) (right : feasible N B)
    (sup : Supports N (changed A B) G) (D : Division (changed A B) G n b)
    (cost : 6*(D.cost:ℝ) ≤ γ*(changed A B).card)
    (bad : (1+γ)*B.card < (A.card:ℝ)) : ∃ T, Move N b A T := by
  by_contra stop
  have dis : Disjoint (A \ B) (B \ A) := disjoint_left.mpr fun _ u v =>
    (mem_sdiff.mp u).2 (mem_sdiff.mp v).1
  have eq : (changed A B).card = (A \ B).card + (B \ A).card := card_union_of_disjoint dis
  rw [eq,Nat.cast_add] at cost
  have e := exchange_ratio pos small (boundary_estimate left right sup D stop) cost
  have a := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_sdiff_add_card_inter A B)
  have g := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (card_sdiff_add_card_inter B A)
  rw [inter_comm B A] at g
  push_cast at a g
  nlinarith [mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) (A ∩ B).card)]

end SmallCover.Draft.Exchange
