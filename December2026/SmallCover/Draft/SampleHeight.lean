import SmallCover.Draft.PlaneDiagram

/-! Measure the widths of the input rationals and integer cuts. All samples are actual outputs of the rational arrangement algorithm. No real-coordinate witness needs to be chosen in the overlay. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Grid.DistrictData Lattice
variable {n B R : ℕ} {E : Fin n → Edge} {L : Finset ℤ}

def own (q : ℚ) := max q.num.natAbs.log2 q.den.log2 + 1
theorem own_ok (q : ℚ) : RatBits q (own q) := by
  apply ratBits_of_num_den
  · rw [← Int.natCast_natAbs]
    exact_mod_cast (Nat.lt_log2_self (n:=q.num.natAbs)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _)))
  exact_mod_cast (Nat.lt_log2_self (n:=q.den)).le.trans
    (Nat.pow_le_pow_right (by decide) (show q.den.log2+1 ≤ own q from Nat.succ_le_succ (le_max_right _ _)))

theorem own_le {q : ℚ} (h : RatBits q B) : own q ≤ B+1 := by
  have b (m : ℕ) (l : m ≤ 2^B) : m.log2 ≤ B := by
    by_cases z : m = 0
    · simp [z]
    exact Nat.le_of_lt_succ ((Nat.log2_lt z).mpr (l.trans_lt (by rw [pow_succ]; exact lt_mul_of_one_lt_right (by positivity) (by decide))))
  obtain ⟨u,v⟩ := h.num_den
  rw [← Int.natCast_natAbs] at u
  exact Nat.succ_le_succ (max_le (b _ (by exact_mod_cast u)) (b _ (by exact_mod_cast v)))

def height (E : Fin n → Edge) := Finset.univ.sup fun i : Fin n × Fin 2 × Fin 2 =>
  own (E i.1 i.2.1 i.2.2)
def extent (L : Finset ℤ) := L.sup Int.natAbs

theorem at_height (E : Fin n → Edge) : EdgeHeight E (height E) :=
  fun i v j => (own_ok _).mono (Finset.le_sup
    (f:=fun a : Fin n × Fin 2 × Fin 2 => own (E a.1 a.2.1 a.2.2)) (Finset.mem_univ (i,v,j)))
theorem height_bound (h : EdgeHeight E B) : height E ≤ B+1 :=
  Finset.sup_le fun i _ => own_le (h i.1 i.2.1 i.2.2)
theorem extent_bound (k : ∀ a ∈ L, |a| ≤ (R:ℤ)) : extent L ≤ R := by
  apply Finset.sup_le
  intro z hz
  have e := k z hz
  rw [← Int.natCast_natAbs] at e
  exact Int.ofNat_le.mp e

def width (E : Fin n → Edge) (L : Finset ℤ) := 6*height E+3+extent L
def fitsLine (p : Equation) (W : ℕ) := RatBits p.a W ∧ RatBits p.b W ∧ RatBits p.c W

theorem axis_fit (i : Fin 2) {z : ℚ} (h : RatBits z B) : fitsLine (axis i z) B := by
  have u := ratBits_one.mono (Nat.zero_le B)
  fin_cases i
  · exact ⟨u,ratBits_zero _,h.neg⟩
  exact ⟨ratBits_zero _,u,h.neg⟩

theorem all_fit (E : Fin n → Edge) (L : Finset ℤ) :
    ∀ j, fitsLine (rows E L j) (width E L) := by
  have h := at_height E
  rintro (i|⟨i,v⟩|⟨i,z⟩|u)
  · obtain ⟨a,b,c⟩ := normal_bits h i
    exact ⟨a.mono (by unfold width; omega),b.mono (by unfold width; omega),c.mono (by unfold width; omega)⟩
  · exact axis_fit 0 ((h i v 0).mono (by unfold width; omega))
  · apply axis_fit
    apply ratBits_integer
    have l : z.val.natAbs ≤ extent L := Finset.le_sup (f:=Int.natAbs) z.property
    have t := l.trans ((Nat.lt_two_pow_self (n:=extent L)).le.trans
      (Nat.pow_le_pow_right (by decide) (show extent L ≤ width E L from Nat.le_add_left _ _)))
    rw [← Int.natCast_natAbs]; exact_mod_cast t
  exact axis_fit 0 (ratBits_zero _)

def rowsNo (n k : ℕ) := 3*n + 2*k + 1
def fieldSize (W : ℕ) := 616*W+248
def reserve (E : Fin n → Edge) (L : Finset ℤ) :=
  (arrange Finset.univ.toList (start n L) (matrix (rows E L)) (rhs (rows E L)) (width E L)).work

theorem sample_registers (E : Fin n → Edge) (L : Finset ℤ) :
    reserve E L ≤ arrangementTime (rowsNo n L.card) (width E L) ∧
    ∀ i : IndexOf E L, ∀ k, RatBits (pick E L i k) (fieldSize (width E L)) := by
  let V := rows E L
  have len : (Finset.univ : Finset (Tags n L)).toList.length ≤ rowsNo n L.card := by
    rw [Finset.length_toList,Finset.card_univ,tags_count]; exact le_rfl
  have fit (i k) : RatBits (matrix V i k) (width E L) := by
    obtain ⟨a,b,_⟩ := all_fit E L i
    fin_cases k
    · exact a
    · exact b
    exact ratBits_zero _
  obtain ⟨a,g⟩ := arrangement_cost _ (start n L) (matrix V) (rhs V)
    (rationalSpatialForms (matrix V)) (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k)
    len fit (fun i => (all_fit E L i).2.2)
  exact ⟨a,fun i => g _ (entry_mem _ _ i)⟩

end SmallCover.Draft.OverlayProof
