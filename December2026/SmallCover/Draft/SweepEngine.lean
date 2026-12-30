import SmallCover.Draft.SweepLists
import SmallCover.Draft.SweepEnum
import SmallCover.Draft.PaidMarks

/-! A list implementation that reconstructs the cover as it goes. The key discards expired placements, while the associated solution retains them for output. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Finset Sweep Ray
variable {N q j : ℕ} {P : Set Plane} {f : Bits}

def trials (f : Bits) (j : ℕ) (A : Selection N q) : List (Selection N q) :=
  ((options N q j).filter fun B => checkRow f j ((state j A).1 ∪ B)).map fun B => A ∪ B

def historyOK (P : Set Plane) (j : ℕ) (A : Selection N q) :=
  (∀ c ∈ A, c.2.val-q < j) ∧ covers (grid P N q) j A

theorem trial_ok (h : correctBits f P) {A U : Selection N q} (ok : historyOK P j A)
    (m : U ∈ trials f j A) : historyOK P (j+1) U := by
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp m
  obtain ⟨s,g⟩ := List.mem_filter.mp hB
  have bornB (c) (hc : c ∈ B) : c.2.val-q = j :=
    (mem_filter.mp ((mem_powerset.mp ((option_iff P j B).mp s)) hc)).2
  constructor
  · intro c hc
    rcases mem_union.mp hc with u|v
    · exact Nat.lt_succ_of_lt (ok.1 c u)
    rw [bornB c v]; omega
  intro r hr
  by_cases e : r = j
  · subst r
    exact fits_mono _ ((checkRow_iff h _ _).mp g)
      (Finset.union_subset_union (Finset.filter_subset _ _) (by rfl))
  exact fits_mono _ (ok.2 r (by omega)) subset_union_left

theorem key_union {A B : Selection N q} (ok : historyOK P j A)
    (s : B ∈ options N q j) :
    state (j+1) (A ∪ B) =
      (front (grid P N q) (j+1) ((state j A).1 ∪ B),(state j A).2 + B.card) := by
  have d : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro c a b
    have e : c.2.val-q = j :=
      (mem_filter.mp ((mem_powerset.mp ((option_iff P j B).mp s)) b)).2
    exact (ok.1 c a).ne e
  apply Prod.ext
  · exact (expire (grid P N q) j A B).symm
  exact Finset.card_union_of_disjoint d

theorem trial_keys (h : correctBits f P) {A : Selection N q} (ok : historyOK P j A) :
    entries (state (j+1)) (trials f j A) = extend (grid P N q) j (state j A) := by
  ext a
  simp only [entries,trials,List.mem_toFinset,List.mem_map,List.mem_filter,
    extend,mem_image,mem_filter]
  constructor
  · rintro ⟨_,⟨B,⟨s,g⟩,rfl⟩,rfl⟩
    exact ⟨B,⟨(option_iff P j B).mp s,(checkRow_iff h _ _).mp g⟩,(key_union ok s).symm⟩
  rintro ⟨B,⟨s,g⟩,rfl⟩
  have e := (option_iff P j B).mpr s
  exact ⟨_,⟨B,⟨e,(checkRow_iff h _ _).mpr g⟩,rfl⟩,key_union ok e⟩

def candidates (f : Bits) (j : ℕ) (L : List (Selection N q)) := L.flatMap (trials f j)
def nextRow (f : Bits) (j : ℕ) (L : List (Selection N q)) :=
  maintain (state (j+1)) (candidates f j L)

theorem nextRow_spec (h : correctBits f P) {L : List (Selection N q)}
    (ok : ∀ A ∈ L, historyOK P j A)
    (eq : entries (state j) L = table (grid P N q) j) :
    (∀ A ∈ nextRow f j L, historyOK P (j+1) A) ∧
      entries (state (j+1)) (nextRow f j L) = table (grid P N q) (j+1) := by
  constructor
  · intro A e
    obtain ⟨B,b,g⟩ := List.mem_flatMap.mp (maintain_sub _ _ e)
    exact trial_ok h (ok B b) g
  rw [nextRow,maintain_keys,table,← eq]
  congr 1
  ext a
  rw [mem_biUnion]
  constructor
  · intro e
    obtain ⟨A,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
    obtain ⟨B,b,g⟩ := List.mem_flatMap.mp m
    refine ⟨state j B,List.mem_toFinset.mpr (List.mem_map.mpr ⟨B,b,rfl⟩),?_⟩
    rw [← trial_keys h (ok B b)]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨A,g,rfl⟩)
  rintro ⟨k,m,e⟩
  obtain ⟨B,b,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  rw [← trial_keys h (ok B b)] at e
  obtain ⟨A,g,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp e)
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨A,List.mem_flatMap.mpr ⟨B,b,g⟩,rfl⟩)

end SmallCover.Draft.Planar
