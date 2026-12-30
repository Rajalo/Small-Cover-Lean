import SmallCover.Draft.BlockRows

/-! Eight parity waves, with a disjoint charge to the comparison cover for each new job. The lists and their order are fixed before the local computations. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {J : Type} [DecidableEq J]
def blockColor (u : Block) : Fin 8 :=
  ⟨(4*(u 0%2)+2*(u 1%2)+(u 2%2)).toNat,by omega⟩
theorem neighbors_differ {u v : Block} (h : within u v 1) (e : blockColor u = blockColor v) :
    u = v := by
  have g := congrArg Fin.val e
  simp only [blockColor] at g
  ext i
  apply parity (h i)
  fin_cases i <;> simp <;> omega

structure BlockTable (J : Type) [DecidableEq J] where
  rows : Block → List (Finset J)
  near : ∀ u v j, j ∈ rowJobs (rows u) → j ∈ rowJobs (rows v) → within u v 1

variable (B : BlockTable J)
def BlockTable.policy : Scans J where
  color := blockColor
  incident u := rowJobs (B.rows u)
  choose u := pickRows (B.rows u)
  valid u := picks_local (B.rows u)
  near := B.near

def BlockTable.fresh (A : Finset J) (u : Block) :=
  pickRows (B.rows u) (A ∩ rowJobs (B.rows u))

theorem BlockTable.new_only (A : Finset J) (u : Block) : Disjoint A (B.fresh A u) := by
  refine disjoint_left.mpr fun j hj g => ?_
  exact disjoint_left.mp (fresh_rows (B.rows u) _) (mem_inter.mpr
    ⟨hj,picks_local _ _ g⟩) g

def wave (W : Finset Block) (t : ℕ) := W.filter fun u => (blockColor u).val = t
theorem BlockTable.parallel_charge (W : Finset Block) (t : ℕ) {O : Finset J} {k : ℕ}
    (h : ∀ u ∈ W, benchmark (B.rows u) O k) (A : Finset J) :
    charged O k ((wave W t).biUnion (B.fresh A)) := by
  have disj : (↑(wave W t) : Set Block).PairwiseDisjoint (fun u => O ∩ B.fresh A u) := by
    intro u hu v hv ne
    change Disjoint (O ∩ B.fresh A u) (O ∩ B.fresh A v)
    apply disjoint_left.mpr
    intro j a b
    have z := B.near u v j (picks_local _ _ (mem_inter.mp a).2)
      (picks_local _ _ (mem_inter.mp b).2)
    exact ne (neighbors_differ z (Fin.ext
      ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)))
  unfold charged
  rw [inter_biUnion,card_biUnion disj,Finset.mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun u hu =>
    (scan_rows (h u (mem_filter.mp hu).1) _).1)

theorem BlockTable.run_ok (W : Finset Block) {O : Finset J} {k : ℕ}
    (h : ∀ u ∈ W, benchmark (B.rows u) O k) (t : ℕ) :
    let S := B.policy.run W t
    charged O k S ∧
    (∀ u ∈ W, (blockColor u).val < t → ∀ R ∈ B.rows u, ∃ j ∈ R, j ∈ S) ∧
    ∀ j ∈ S, ∃ u ∈ W, j ∈ B.policy.incident u := by
  induction t with
  | zero => simp [Scans.run,charged]
  | succ t ih =>
    let A := B.policy.run W t
    let M := (wave W t).biUnion (B.fresh A)
    change charged O k (A ∪ M) ∧ _ ∧ _
    have dis : Disjoint A M := by
      apply disjoint_left.mpr
      intro j a g
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp g
      exact disjoint_left.mp (B.new_only _ u) a hu
    refine ⟨charged_add ih.1 (B.parallel_charge W t h A) dis,?_,?_⟩
    · intro u hu tc R r
      by_cases e : (blockColor u).val < t
      · obtain ⟨j,a,g⟩ := ih.2.1 u hu e R r
        exact ⟨j,a,mem_union_left M g⟩
      obtain ⟨j,jr,g⟩ := (scan_rows (h u hu) (A ∩ rowJobs (B.rows u))).2 R r
      refine ⟨j,jr,?_⟩
      change j ∈ A ∪ M
      rcases mem_union.mp g with a|a
      · exact mem_union_left _ (mem_inter.mp a).1
      exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,by omega⟩,a⟩)
    intro j g
    change j ∈ A ∪ M at g
    rcases mem_union.mp g with a|a
    · exact ih.2.2 j a
    obtain ⟨u,hu,uj⟩ := mem_biUnion.mp a
    exact ⟨u,(mem_filter.mp hu).1,picks_local _ _ uj⟩

end SmallCover.Draft.Grid
