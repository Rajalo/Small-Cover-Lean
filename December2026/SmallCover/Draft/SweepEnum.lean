import SmallCover.Draft.SweepWork
import SmallCover.Draft.TileInterior

/-! Concrete row choices and coverage tests. The masks are generated only on placements born in the current row. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Sweep Finset
abbrev Bits := ℕ → ℕ → Bool
abbrev Selection (N q : ℕ) := Finset (Placement N q)
variable {N q : ℕ} {P : Set Plane} {f : Bits}

def placements (N q : ℕ) : List (Placement N q) :=
  ((List.finRange (N+q)).product (List.finRange (N+q))).dedup
def born (N q j : ℕ) := (placements N q).filter fun c => decide (c.2.val-q = j)
def options (N q j : ℕ) : List (Selection N q) := (born N q j).sublists.map List.toFinset
def eligible (N q i j : ℕ) := (placements N q).filter fun c =>
  decide (i ≤ c.1.val ∧ c.1.val ≤ i+q ∧ j ≤ c.2.val ∧ c.2.val ≤ j+q)
def checkRow (f : Bits) (j : ℕ) (A : Selection N q) :=
  (List.range N).all fun i => !(f i j) || (eligible N q i j).any (fun c => decide (c ∈ A))
def state (j : ℕ) (A : Selection N q) : Entry (Placement N q) :=
  (A.filter (fun c => j ≤ c.2.val),A.card)

theorem placements_mem (c : Placement N q) : c ∈ placements N q := by
  rcases c with ⟨a,b⟩
  simp [placements,List.mem_product]
theorem born_eq (P : Set Plane) (N q j : ℕ) :
    (born N q j).toFinset = newAt (grid P N q) j := by
  ext c; simp [born,placements_mem,newAt,grid]
theorem option_iff (P : Set Plane) (j : ℕ) (a : Selection N q) :
    a ∈ options N q j ↔ a ∈ (newAt (grid P N q) j).powerset := by
  rw [options,List.mem_map,Finset.mem_powerset,← born_eq]
  constructor
  · rintro ⟨s,hs,rfl⟩ c hc
    exact List.mem_toFinset.mpr ((List.mem_sublists.mp hs).subset (List.mem_toFinset.mp hc))
  intro h
  refine ⟨(born N q j).filter (fun x => decide (x ∈ a)),List.mem_sublists.mpr List.filter_sublist,?_⟩
  ext c
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun m => ⟨List.mem_toFinset.mp (h m),m⟩⟩

theorem option_count (N q j : ℕ) :
    (options N q j).length ≤ 2^((N+q)*(q+1)) := by
  rw [options,List.length_map,List.length_sublists]
  have d : (born N q j).Nodup := (List.nodup_dedup _).filter _
  rw [← List.toFinset_card_of_nodup d,born_eq ∅]
  exact Nat.pow_le_pow_right (by decide) (new_bound ∅ N q j)

theorem eligible_iff (i j : ℕ) (c : Placement N q) :
    c ∈ eligible N q i j ↔ c ∈ choices N q i j := by
  simp [eligible,placements_mem,choices,span,and_assoc]
def correctBits (f : Bits) (P : Set Plane) := ∀ i j, f i j = true ↔ marked P i j

theorem checkRow_iff (h : correctBits f P) (j : ℕ) (A : Selection N q) :
    checkRow f j A = true ↔ fits (grid P N q) j A := by
  rw [checkRow,List.all_eq_true]
  constructor
  · intro g X hX
    obtain ⟨i,m,rfl⟩ := mem_image.mp hX
    obtain ⟨r,a⟩ := mem_filter.mp m
    have u := g i (List.mem_range.mpr (mem_range.mp r))
    rw [(h i j).mpr a] at u
    simp only [Bool.not_true,Bool.false_or,List.any_eq_true,eligible_iff,decide_eq_true_eq] at u
    obtain ⟨c,e,b⟩ := u
    exact ⟨c,b,e⟩
  intro g i hi
  cases e : f i j with
  | false => rfl
  | true =>
    obtain ⟨c,l,m⟩ := g _ (mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_range.mpr (List.mem_range.mp hi),(h i j).mp e⟩,rfl⟩)
    rw [Bool.or_eq_true]
    exact .inr (List.any_eq_true.mpr ⟨c,(eligible_iff i j c).mpr m,
      decide_eq_true l⟩)

end SmallCover.Draft.Planar
