import SmallCover.Draft.WindowGroups

/-! Generating the graph of each window. Counts include voxel records even when empty, both incidence directions, and copies of the shared-patch edges. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {I : Type} [DecidableEq I] {b : ℕ}
abbrev Coord := Index 3
def copies (b : ℕ) (k : I → Coord) (L : Finset I) :=
  L.biUnion fun i => (startsAt b (k i)).image (fun a => (a,i))

theorem copies_exact (k : I → Coord) (L : Finset I) (a : Coord) (i : I) :
    (a,i) ∈ copies b k L ↔ i ∈ L ∧ win 0 (k i) ⊆ win b a := by
  rw [copies,mem_biUnion,← copied_atom]
  constructor
  · rintro ⟨j,hj,h⟩
    obtain ⟨z,hz,eq⟩ := mem_image.mp h
    cases eq
    exact ⟨hj,hz⟩
  · exact fun g => ⟨i,g.1,mem_image_of_mem _ g.2⟩

theorem copy_size (k : I → Coord) (L : Finset I) (b : ℕ) :
    (copies b k L).card ≤ L.card*(b+1)^3 := by
  have aux (i : I) : ((startsAt b (k i)).image (fun a => (a,i))).card ≤ (b+1)^3 :=
    card_image_le.trans (card_image_le.trans (by simp [Digits,Fintype.card_fun]))
  exact card_biUnion_le.trans (by simpa using sum_le_sum (s:=L) (fun i _ => aux i))

def walls (b : ℕ) (k : I → Coord) (E : Finset (I × I)) :=
  (copies b (fun p => k p.1) E).filter fun p => p.1 ∈ startsAt b (k p.2.2)

theorem walls_exact (k : I → Coord) (E : Finset (I × I)) (a : Coord) (i j : I) :
    (a,i,j) ∈ walls b k E ↔ (i,j) ∈ E ∧ win 0 (k i) ⊆ win b a ∧ win 0 (k j) ⊆ win b a := by
  rw [walls,mem_filter,copies_exact,copied_atom,and_assoc]

theorem graph_tables {S : Set (Pt 3)} {k : I → Coord} {A : I → Set (Pt 3)}
    (E : Finset (I × I)) (correct : ∀ i j, (i,j) ∈ E ↔ faceEdge S k A i j)
    {a : Coord} (i j : kept k b a) :
    (a,i.val,j.val) ∈ walls b k E ↔ induced S k A b a i j := by
  rw [walls_exact,correct,and_iff_right i.property,and_iff_left j.property]
  rfl

omit [DecidableEq I] in
theorem linear_total (L : Finset Coord) (R : Finset I) (key : I → Coord)
    (has : ∀ i ∈ R, key i ∈ L) (n : ℕ) (cap : ∀ u ∈ L, (R.filter fun i => key i = u).card ≤ n) :
    R.card ≤ L.card*n := by
  have g := sum_fiberwise_of_maps_to has (fun _ => (1:ℕ))
  simpa using (show ∑ i ∈ R, (1:ℕ) ≤ L.card*n from by
    rw [← g]
    exact le_trans (sum_le_sum fun u hu => by simpa using cap u hu) (by simp))

theorem graph_records (L : Finset Coord) (U : Finset I) (E : Finset (I × I))
    (k : I → Coord) (n : ℕ) (hn : 1 ≤ n) (hb : 1 ≤ b)
    (cu : U.card ≤ L.card*n) (ce : E.card ≤ L.card*n) :
    (copies b id L).card + 2*(copies b k U).card + (walls b k E).card ≤
      32*b^3*n*L.card := by
  have c₁ := copy_size id L b
  have c₂ := (copy_size k U b).trans (Nat.mul_le_mul_right _ cu)
  have c₃ : (walls b k E).card ≤ L.card*n*(b+1)^3 :=
    (card_filter_le _ _).trans ((copy_size _ E b).trans (Nat.mul_le_mul_right _ ce))
  have c₄ := c₁.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right L.card hn))
  have g := Nat.mul_le_mul_left (L.card*n) (Nat.pow_le_pow_left
    (show b+1 ≤ 2*b by omega) 3)
  nlinarith only [c₂,c₃,c₄,g]

end SmallCover.Draft.Grid
