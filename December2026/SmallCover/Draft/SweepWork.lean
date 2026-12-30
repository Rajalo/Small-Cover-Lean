import SmallCover.Draft.RationalMarks
import SmallCover.EventBits

/-! The work of the row dynamic program, including every attempted transition, every pair in dominance pruning and every terminal row of the marking tests. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Finset Sweep
variable (P : Set Plane) (N q : ℕ)
def proposals (j : ℕ) := (table (grid P N q) j).biUnion (extend (grid P N q) j)
def attempts (j : ℕ) := (table (grid P N q) j).card * (newAt (grid P N q) j).powerset.card

theorem new_bound (j : ℕ) : (newAt (grid P N q) j).card ≤ (N+q)*(q+1) := by
  let F := newAt (grid P N q) j
  have h (c : ↥F) : j ≤ c.val.2.val ∧ c.val.2.val-j < q+1 := by
    have e : c.val.2.val-q = j := (mem_filter.mp c.property).2
    omega
  let f (c : ↥F) : Fin (N+q) × Fin (q+1) := (c.val.1,⟨c.val.2.val-j,(h c).2⟩)
  have inj : Function.Injective f := by
    intro a b eq
    have ha := (h a).1
    have hb := (h b).1
    have g : a.val.2.val-j = b.val.2.val-j := congrArg (fun p => p.2.val) eq
    exact Subtype.ext (Prod.ext (congrArg (fun p => p.1) eq) (Fin.ext (by omega)))
  simpa [F] using Fintype.card_le_of_injective f inj

theorem proposal_bound (j : ℕ) : (proposals P N q j).card ≤ attempts P N q j := by
  refine card_biUnion_le.trans ?_
  have h (a : Entry (Placement N q)) :
      (extend (grid P N q) j a).card ≤ (newAt (grid P N q) j).powerset.card :=
    card_image_le.trans (card_filter_le _ _)
  simpa [attempts] using sum_le_sum (s:=table (grid P N q) j) (fun a _ => h a)

theorem attempt_bound (j : ℕ) :
    attempts P N q j ≤ 2^(2*((N+q)*(q+1))) := by
  rw [attempts,card_powerset,two_mul,pow_add]
  exact Nat.mul_le_mul (state_bound _ _ _ _) (Nat.pow_le_pow_right (by decide) (new_bound _ _ _ _))

theorem scaled_width (M : ℕ) (hm : 1 ≤ M) (hq : 1 ≤ q) :
    (M*q+q)*(q+1) ≤ 4*M*q^2 := by
  calc
    _ ≤ (M*q+M*q)*(q+q) := Nat.mul_le_mul
      (Nat.add_le_add_left (Nat.le_mul_of_pos_left q hm) _) (Nat.add_le_add_left hq _)
    _ = _ := by ring

theorem sweep_comparisons (M : ℕ) (hm : 1 ≤ M) (hq : 1 ≤ q) :
    (∑ j ∈ range (M*q), (attempts P (M*q) q j + (proposals P (M*q) q j).card^2)) ≤
      M*q * 2^(16*M*q^2+1) := by
  have h (j : ℕ) : attempts P (M*q) q j + (proposals P (M*q) q j).card^2 ≤
      2^(16*M*q^2+1) := by
    have a := attempt_bound P (M*q) q j
    have p := (proposal_bound P (M*q) q j).trans a
    have w := scaled_width q M hm hq
    rw [pow_succ 2, mul_two]
    refine Nat.add_le_add (a.trans (Nat.pow_le_pow_right (by decide) ?_)) ?_
    · nlinarith only [w,Nat.zero_le (M*q^2)]
    · apply (Nat.pow_le_pow_left p 2).trans
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith only [w])
  simpa using sum_le_sum (s:=range (M*q)) (fun j _ => h j)

theorem marking_rows (m N p : ℕ) :
    N^2 * p * Fintype.card (FMRows 2 ((Fin m ⊕ Fin 4) × Bool)) ≤
      N^2 * p * (2*(m+4)+1)^4 := by
  apply Nat.mul_le_mul_left
  have h := signEvents_card_bound (J:=Fin m ⊕ Fin 4) 2
  simp only [Fintype.card_sum,Fintype.card_fin] at h
  exact (Nat.le_succ _).trans h

end SmallCover.Draft.Planar
