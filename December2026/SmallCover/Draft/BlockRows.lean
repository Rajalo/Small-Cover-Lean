import SmallCover.Draft.OutputSchedule

/-! An actual block decision. Process the atom rows in list order. A fresh row selects all of its jobs and a marked row selects none. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {J : Type} [DecidableEq J]

def rowJobs (L : List (Finset J)) := L.toFinset.biUnion id
def pickRows : List (Finset J) → Finset J → Finset J
  | [], _ => ∅
  | R::L, A => if Disjoint R A then R ∪ pickRows L (A ∪ R) else pickRows L A

theorem row_jobs {L : List (Finset J)} {j : J} :
    j ∈ rowJobs L ↔ ∃ R ∈ L, j ∈ R := by simp [rowJobs]

theorem picks_local (L : List (Finset J)) (A) : pickRows L A ⊆ rowJobs L := by
  induction L generalizing A with
  | nil => simp [pickRows]
  | cons R L ih =>
    intro j h
    apply row_jobs.mpr
    have old (B) (hj : j ∈ pickRows L B) : ∃ T ∈ R::L, j ∈ T := by
      obtain ⟨T,g,f⟩ := row_jobs.mp (ih B hj)
      exact ⟨T,List.mem_cons_of_mem _ g,f⟩
    rw [pickRows] at h
    split at h
    · rcases mem_union.mp h with m|m
      · exact ⟨R,List.mem_cons_self,m⟩
      exact old _ m
    exact old _ h

theorem fresh_rows (L : List (Finset J)) (A) : Disjoint A (pickRows L A) := by
  induction L generalizing A with
  | nil => simp [pickRows]
  | cons R L ih =>
    rw [pickRows]
    split
    · rename_i g
      exact disjoint_union_right.mpr ⟨g.symm,(ih (A ∪ R)).mono_left subset_union_left⟩
    exact ih _

def charged (O : Finset J) (k : ℕ) (U : Finset J) := U.card ≤ k*(O ∩ U).card
theorem charged_add {U V O : Finset J} {k : ℕ} (hu : charged O k U) (hv : charged O k V)
    (d : Disjoint U V) : charged O k (U ∪ V) := by
  unfold charged
  rw [card_union_of_disjoint d,inter_union_distrib_left,card_union_of_disjoint
    (d.mono inter_subset_right inter_subset_right),mul_add]
  exact Nat.add_le_add hu hv

def benchmark (L : List (Finset J)) (O : Finset J) (k : ℕ) :=
  ∀ R ∈ L, R.card ≤ k ∧ (O ∩ R).Nonempty

theorem scan_rows {O : Finset J} {k : ℕ} {L : List (Finset J)} (h : benchmark L O k) (A) :
    charged O k (pickRows L A) ∧ ∀ R ∈ L, ∃ j ∈ R, j ∈ A ∪ pickRows L A := by
  induction L generalizing A with
  | nil => simp [charged,pickRows]
  | cons R L ih =>
    obtain ⟨cap,hit⟩ := h R List.mem_cons_self
    have tail : benchmark L O k := fun T g => h T (List.mem_cons_of_mem _ g)
    rw [pickRows]
    split
    · obtain ⟨cost,cov⟩ := ih tail (A ∪ R)
      have pay : charged O k R := cap.trans (Nat.le_mul_of_pos_right k (card_pos.mpr hit))
      refine ⟨charged_add pay cost ((fresh_rows L _).mono_left subset_union_right),?_⟩
      intro T m
      rw [← union_assoc]
      rcases List.mem_cons.mp m with rfl|g
      · obtain ⟨j,hj⟩ := hit
        have e := (mem_inter.mp hj).2
        exact ⟨j,e,mem_union_left _ (mem_union_right _ e)⟩
      exact cov _ g
    rename_i bad
    obtain ⟨cost,cov⟩ := ih tail A
    refine ⟨cost,?_⟩
    intro T m
    rcases List.mem_cons.mp m with rfl|g
    · obtain ⟨j,hj,hj'⟩ := not_disjoint_iff.mp bad
      exact ⟨j,hj,mem_union_left _ hj'⟩
    exact cov _ g

end SmallCover.Draft.Grid
