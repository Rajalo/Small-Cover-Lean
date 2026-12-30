import SmallCover.Draft.VegasCharge

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

open Scan
open RationalVerifier (rows seed rows_length)

def planes (n s : ℕ) := n+6*(s+1)
def items (r : ℕ) := 4*(2*r+1)^3
def digits (n B : ℕ) := max (width B) (max (B+1) (precision n B) + 1)

theorem scan_width (ht : inputHeight M B) (h : z ∈ scan (meshLo M) (meshHi M)) (j : Fin 3) :
    RatBits (rationalGridCorner z j) (B+1) := by
  have q {r} (hr : r ∈ axisList M j) : |(r:ℝ)| ≤ 2^B := by
    obtain ⟨⟨i,v⟩,_,rfl⟩ := Finset.mem_image.mp hr
    exact absolute (ht i v j).1
  have a := (abs_le.mp (q (show floorVertex M j ∈ axisList M j from Finset.min'_mem _ _))).1
  have u := (abs_le.mp (q (show ceilVertex M j ∈ axisList M j from Finset.max'_mem _ _))).2
  have l : -((2:ℤ)^B) ≤ ⌊(floorVertex M j:ℝ)⌋ := Int.le_floor.mpr (by exact_mod_cast a)
  have r : ⌊(ceilVertex M j:ℝ)⌋ ≤ (2:ℤ)^B := by
    have g := (Int.floor_le (ceilVertex M j:ℝ)).trans u
    exact_mod_cast g
  have b : gridCoordinates z j ∈ slab (floorVertex M j) (ceilVertex M j) := by
    obtain ⟨hz,hv⟩ := Finset.mem_product.mp h
    obtain ⟨hv,hw⟩ := Finset.mem_product.mp hv
    fin_cases j
    · exact hz
    · exact hv
    · exact hw
  have c : rationalGridCorner z j = (gridCoordinates z j:ℚ) := by fin_cases j <;> rfl
  rw [c]
  apply ratBits_integer
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp b
  have p : (0:ℤ) < 2^B := by positivity
  rw [pow_succ,abs_le]
  omega

/-! Joint bounds for the zero-candidate occupancy test and the
verification of a positive-size sample. -/
def TableBound {s : ℕ} (M : Fin n → Triple) (B : ℕ) (b : Fin n → ℚ)
    (g : Sample) (c : Fin s → Sample) : Prop :=
  let T := arrange (rows n s) (seed n s) (rationalCoverMatrix (ratA M))
    (rationalCoverOffsets b g c) (digits n B)
  T.work ≤ arrangementTime (planes n s) (digits n B) ∧
  T.val.card ≤ items (planes n s) ∧
  ∀ q ∈ T.val, ∀ j, RatBits (q j) (616*digits n B+248)

omit [NeZero n] in
theorem build_table {s : ℕ} (ht : inputHeight M B) {b : Fin n → ℚ} {g : Sample} {c : Fin s → Sample}
    (h : ∀ j, RatBits (b j) (width B))
    (hg : ∀ j, RatBits (g j) (max (B+1) (precision n B)))
    (hc : ∀ i j, RatBits (c i j) (max (B+1) (precision n B))) :
    TableBound M B b g c := by
  have m := rationalCoverMatrix_matches (I:=Fin s) _ (f M) (rat_forms M)
  have k := fun i j => congrFun (congrFun m i) j
  have eq : (rows n s).length = planes n s := rows_length n s
  obtain ⟨a,w⟩ := arrangement_cost (rows n s) (seed n s) _ _ _ k eq.le
    (fun i j => (rationalCoverMatrix_bits _ _ (normal_bits ht) i j).mono (le_max_left _ _))
    (rationalCoverOffsets_bits b g c _ _ h hg hc)
  refine ⟨a,?_,w⟩
  have d := listedArrangementPoints_card (rows n s) (seed n s) _ (rationalCoverOffsets b g c) _ k
  rw [eq] at d
  exact d

theorem scan_table (ht : inputHeight M B) (h : z ∈ scan (meshLo M) (meshHi M)) :
    TableBound M B (ratB M) (rationalGridCorner z) (Fin.elim0 : Fin 0 → Sample) :=
  build_table ht (fun j => (ratBits_integer _ _ (plane_height ht j).2).mono (by unfold width;omega))
    (fun j => (scan_width ht h j).mono (le_max_left _ _)) (fun i => Fin.elim0 i)

theorem verify_table (T : Triangulated M P) (co : IsCompact P) (ht : inputHeight M B)
    (occ : z ∈ occupiedGrid P) {s : ℕ} (r : Fin s → label M B z) :
    TableBound M B (displacement M z) 0 (fun i => rationalTranslationValue (r i).1) :=
  build_table ht (offset_bits T co ht occ) (fun _ => ratBits_zero _)
    (fun i j => (rationalTranslationValue_bits
      (show candidateDenominator n (27*B+5) ≤ 2^precision n B from le_rfl) (r i).1 j).mono (le_max_right _ _))

end SmallCover.Draft.Vegas

