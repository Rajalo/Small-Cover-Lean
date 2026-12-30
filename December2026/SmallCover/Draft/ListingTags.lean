import SmallCover.Draft.MomentTags
import SmallCover.Draft.TaggedCross

/-! An effective local numbering by the first occurrence of a node. The proof extends the chosen list to other finite sets only to instantiate the uniform separation theorem. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

deriving instance DecidableEq for Node
variable {α : Type} [DecidableEq α]

def serial (L : List α) (x : α) : ℤ :=
  if x ∈ L then (L.idxOf x:ℤ)+1 else 0
theorem serial_bound (L : List α) (x : α) : 0 ≤ serial L x ∧ serial L x ≤ L.length := by
  unfold serial
  split
  · rename_i h
    have e := List.idxOf_lt_length_iff.mpr h
    omega
  omega
theorem serial_distinct {L : List α} {x y : α} (a : x ∈ L) (b : y ∈ L) (h : x ≠ y) :
    serial L x ≠ serial L y := by
  simp only [serial,if_pos a,if_pos b]
  exact fun e => h ((List.idxOf_inj a b).mp (by omega))

def orderAt (L : List α) (s : Finset α) :=
  if L.toFinset = s then L.dedup else s.toList
theorem order_mem (L : List α) (s : Finset α) (x : α) : x ∈ orderAt L s ↔ x ∈ s := by
  unfold orderAt
  split
  · rename_i h; rw [← h]; simp
  simp
theorem order_length (L : List α) (s : Finset α) : (orderAt L s).length = s.card := by
  have nodup : (orderAt L s).Nodup := by
    unfold orderAt; split
    · exact List.nodup_dedup _
    exact Finset.nodup_toList _
  rw [← List.toFinset_card_of_nodup nodup]
  exact congrArg Finset.card (by ext x; simp [order_mem])

def listTags (L : List α) : Numbering α where
  label s := serial (orderAt L s)
  bound s u := by simpa only [order_length] using serial_bound (orderAt L s) u
  pos s u a := by
    rw [serial,if_pos ((order_mem _ _ _).mpr a)]
    omega
  apart s u v a b := serial_distinct ((order_mem _ _ _).mpr a) ((order_mem _ _ _).mpr b)

theorem list_number {L : List α} {s : Finset α} (h : L.toFinset = s)
    (nd : L.Nodup) (x : α) :
    @number α (listTags L) s x = serial L x := by
  simp only [number,listTags,orderAt,if_pos h,List.dedup_eq_self.mpr nd]

variable {E V : Type} {A : Finset Class}
def names (H : E → Class → V) (W : List (Wire E A)) :=
  (W.map fun w => (endpoints H w).1) ++ (W.map fun w => (endpoints H w).2)
def roster [DecidableEq E] [DecidableEq V] (H : E → Class → V) (W : List (Wire E A)) :=
  (names H W).dedup
theorem names_length (H : E → Class → V) (W : List (Wire E A)) :
    (names H W).length = 2*W.length := by simp [names,two_mul]
variable [DecidableEq E] [DecidableEq V] [Fintype E]

theorem roster_eq (H : E → Class → V) {W : List (Wire E A)}
    (h : ∀ w, w ∈ W) : (roster H W).toFinset = activeNodes H A := by
  ext x
  simp only [List.mem_toFinset,roster,List.mem_dedup,names,List.mem_append,List.mem_map,
    activeNodes,Finset.mem_union,Finset.mem_image,Finset.mem_univ,true_and,h]

theorem roster_length (H : E → Class → V) {W : List (Wire E A)}
    (h : ∀ w, w ∈ W) : (roster H W).length = (activeNodes H A).card := by
  rw [← roster_eq H h,roster,List.toFinset_card_of_nodup (List.nodup_dedup _)]

end SmallCover.Draft.Stars
