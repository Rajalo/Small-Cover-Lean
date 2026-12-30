import SmallCover.Draft.PaidMarks
import SmallCover.QueryBits

/-! Bit costs for exact four-dimensional bounded counting and for the adaptive bisections in the verified unranking program. The polynomial counter is an external primitive. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Lattice
set_option maxHeartbeats 2200000

open Ray Finset
abbrev Rows := List IntegerRow4
structure Counter where
  count : ℕ → Rows → ℕ
  exactCount : ExactCodeCounter count
  time : ℕ → Rows → ℕ
  C : ℕ
  degree : ℕ
  bounded : ∀ {H L W : ℕ} (r : Rows), H ≤ 2^L → (∀ x ∈ r, x.Bits W) →
    time H r ≤ C*((r.length+10)*(W+L+2))^degree

variable (F : Counter) {H L W R : ℕ} {r : Rows}
def cost (F : Counter) (L W R : ℕ) := F.C*((R+10)*(W+L+2))^F.degree

theorem count_size (h : H ≤ 2^L) (r : Rows) : F.count H r ≤ 2^(4*(L+2)) := by
  rw [F.exactCount,← rowIndexSet_card,← Finset.card_range (2^(4*(L+2)))]
  apply card_le_card
  intro x hx
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  exact mem_range.mpr ((translationIndex_bound H t (rowCodeSet_valid ht)).trans_le
    (Nat.pow_le_pow_right (by decide) (translationIndexDepth_bits h)))

theorem count_cost (h : H ≤ 2^L) (k : r.length ≤ R) (b : ∀ x ∈ r, x.Bits W) :
    F.time H r ≤ cost F L W R := by
  apply (F.bounded r h b).trans
  unfold cost
  gcongr

def steps (F : Counter) (H : ℕ) (r : Rows) (t : ℕ) :=
  selectCountQueries (fun i j => F.count H (r++translationIndexRows H i j))
    (translationIndexDepth H) 0 t

def stage (F : Counter) (H : ℕ) (r : Rows) (u : ℕ × ℕ) :=
  F.time H (r++translationIndexRows H u.1 u.2)

def unrankWork (F : Counter) (H L W : ℕ) (r : Rows) (t : ℕ) :=
  let q := steps F H r t
  (q.map (stage F H r)).sum +
    bitCharge (W+4*(L+2)+r.length+16) (128*(q.length+1)*(r.length+3))
def unrankTime (F : Counter) (L W R : ℕ) :=
  4*(L+2)*cost F L (max W (4*(L+2)+1)) (R+2) +
    bitCharge (W+4*(L+2)+R+16) (128*(4*(L+2)+1)*(R+3))

theorem map_sum_cap {α : Type} (f : α → ℕ) (s : List α) (k : ℕ)
    (h : ∀ x ∈ s, f x ≤ k) : (s.map f).sum ≤ s.length*k := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))) (h a (by simp))

theorem unrank_cost (h : H ≤ 2^L) (k : r.length ≤ R) (b : ∀ x ∈ r, x.Bits W) (t : ℕ) :
    unrankWork F H L W r t ≤ unrankTime F L W R := by
  have d : (steps F H r t).length ≤ 4*(L+2) := by
    rw [steps,selectCountQueries_length,selectCountCalls_eq]
    exact translationIndexDepth_bits h
  apply Nat.add_le_add
  · apply le_trans _ (Nat.mul_le_mul_right _ d)
    apply map_sum_cap
    intro u hu
    exact count_cost F h (by simp [translationIndexRows]; omega)
      (sampling_query_rows_bits _ _ _ _ h r b t u hu)
  apply bitCharge_mono <;> gcongr

end SmallCover.Draft.Lattice
