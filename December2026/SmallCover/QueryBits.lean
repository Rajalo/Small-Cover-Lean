import SmallCover.LatticeBits
import SmallCover.LatticeSampling

/-! Bounds for every interval-count query made by binary rank selection.
This includes the two extra affine inequalities used to restrict an index.
The counter remains an explicit parameter, not a polynomial-time axiom. -/
namespace SmallCover

theorem translationRadix_bits {H L : ℕ} (hH : H ≤ 2^L) :
    (translationRadix H : ℤ) ≤ (2 : ℤ)^(L+2) := by
  have hp : 1 ≤ 2^L := Nat.one_le_two_pow
  have h : translationRadix H ≤ 2^(L+2) := by
    unfold translationRadix
    rw [pow_add]
    norm_num
    omega
  exact_mod_cast h

theorem translationIndexNormal_bits {H L : ℕ} (hH : H ≤ 2^L) :
    ∀ k, |translationIndexNormal H k| ≤ (2 : ℤ)^(3*(L+2)) := by
  have h1 : (1 : ℤ) ≤ translationRadix H := by simp [translationRadix]; omega
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ translationRadix H)
    (translationRadix_bits hH) 3
  rw [← pow_mul,Nat.mul_comm (L+2) 3] at hp
  have h2 : (translationRadix H : ℤ)^2 ≤ (translationRadix H : ℤ)^3 :=
    pow_le_pow_right₀ h1 (by decide)
  have h3 : (translationRadix H : ℤ) ≤ (translationRadix H : ℤ)^3 :=
    le_self_pow₀ h1 (by decide)
  have h0 : (1 : ℤ) ≤ (translationRadix H : ℤ)^3 := one_le_pow₀ h1
  intro k
  fin_cases k <;> simp only [translationIndexNormal,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.head_cons,abs_of_nonneg (by positivity : (0 : ℤ) ≤ (translationRadix H : ℤ)^3),
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ (translationRadix H : ℤ)^2),
    abs_of_nonneg (by positivity : (0 : ℤ) ≤ translationRadix H),abs_one]
  · exact hp
  · exact h2.trans hp
  · exact h3.trans hp
  · exact h0.trans hp

theorem translationIndexOffset_bits {H L : ℕ} (hH : H ≤ 2^L) :
    0 ≤ translationIndexOffset H ∧ translationIndexOffset H ≤ (2 : ℤ)^(4*(L+2)) := by
  have hrad := translationRadix_bits hH
  have hH' : (H : ℤ) ≤ 2^L := by exact_mod_cast hH
  have h1 : (1 : ℤ) ≤ translationRadix H := by simp [translationRadix]; omega
  have hsq := pow_le_pow_left₀ (by positivity : (0 : ℤ) ≤ translationRadix H) hrad 2
  have hbase : (translationRadix H : ℤ) ≤ (translationRadix H : ℤ)^2 := le_self_pow₀ h1 (by decide)
  have hone : (1 : ℤ) ≤ (translationRadix H : ℤ)^2 := one_le_pow₀ h1
  have hsum : (translationRadix H : ℤ)^2+translationRadix H+1 ≤ 4*(2^(L+2))^2 := by
    nlinarith [sq_nonneg (2^(L+2) : ℤ)]
  have hm := mul_le_mul hH' hsum (by positivity : (0 : ℤ) ≤
    (translationRadix H : ℤ)^2+translationRadix H+1) (by positivity : (0 : ℤ) ≤ 2^L)
  have he : (2 : ℤ)^L*(4*(2^(L+2))^2) = 2^(3*L+6) := by ring_nf
  rw [he] at hm
  refine ⟨by unfold translationIndexOffset; positivity,hm.trans ?_⟩
  apply pow_le_pow_right₀ (by norm_num)
  omega

theorem translationIndexRows_bits {H L lo hi : ℕ} (hH : H ≤ 2^L)
    (hlo : lo ≤ 2^(4*(L+2))) (hhi : hi ≤ 2^(4*(L+2))) :
    ∀ row ∈ translationIndexRows H lo hi, row.Bits (4*(L+2)+1) := by
  have hn := translationIndexNormal_bits hH
  have ho := translationIndexOffset_bits hH
  have hl : (lo : ℤ) ≤ 2^(4*(L+2)) := by exact_mod_cast hlo
  have hh : (hi : ℤ) ≤ 2^(4*(L+2)) := by exact_mod_cast hhi
  have hp : (1 : ℤ) ≤ 2^(4*(L+2)) := one_le_pow₀ (by norm_num)
  have hmono : (2 : ℤ)^(3*(L+2)) ≤ 2^(4*(L+2)+1) := by
    apply pow_le_pow_right₀ (by norm_num)
    omega
  intro row hr
  simp only [translationIndexRows,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · constructor
    · intro k
      simpa using (hn k).trans hmono
    · change |translationIndexOffset H-(lo : ℤ)| ≤ _
      rw [abs_le,pow_succ]
      constructor <;> omega
  · constructor
    · exact fun k => (hn k).trans hmono
    · change |(hi : ℤ)-1-translationIndexOffset H| ≤ _
      rw [abs_le,pow_succ]
      constructor <;> omega

/-- The query intervals of the executed branching rule. This trace records one
pair per actual counter call; it does not enumerate lattice points. -/
def selectCountQueries (count : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | d+1, lo, ticket =>
      let mid := lo+2^d
      (lo,mid) :: if ticket < count lo mid then selectCountQueries count d lo ticket
        else selectCountQueries count d mid (ticket-count lo mid)

theorem selectCountQueries_length (count : ℕ → ℕ → ℕ) (d lo ticket : ℕ) :
    (selectCountQueries count d lo ticket).length = selectCountCalls count d lo ticket := by
  rw [selectCountCalls_eq]
  induction d generalizing lo ticket with
  | zero => rfl
  | succ d ih =>
    simp only [selectCountQueries,List.length_cons]
    split_ifs <;> simp only [ih]

theorem selectCountQueries_bounds (count : ℕ → ℕ → ℕ) (d lo ticket : ℕ)
    (q : ℕ × ℕ) (hq : q ∈ selectCountQueries count d lo ticket) :
    lo ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ lo+2^d := by
  induction d generalizing lo ticket with
  | zero => simp [selectCountQueries] at hq
  | succ d ih =>
    have he : lo+2^(d+1) = (lo+2^d)+2^d := by rw [pow_succ]; omega
    simp only [selectCountQueries,List.mem_cons] at hq
    rcases hq with rfl | hq
    · refine ⟨le_rfl,Nat.le_add_right _ _,?_⟩
      rw [he]
      exact Nat.le_add_right _ _
    · split_ifs at hq with h
      · have hi := ih lo ticket hq
        omega
      · have hi := ih (lo+2^d) (ticket-count lo (lo+2^d)) hq
        omega

theorem sampling_query_rows_bits (count : ℕ → List IntegerRow4 → ℕ)
    (H L bits : ℕ) (hH : H ≤ 2^L) (rows : List IntegerRow4)
    (hrows : ∀ row ∈ rows, row.Bits bits) (ticket : ℕ) (q : ℕ × ℕ)
    (hq : q ∈ selectCountQueries (fun lo hi => count H (rows++translationIndexRows H lo hi))
      (translationIndexDepth H) 0 ticket) :
    ∀ row ∈ rows++translationIndexRows H q.1 q.2, row.Bits (max bits (4*(L+2)+1)) := by
  have hq' := selectCountQueries_bounds _ _ _ _ q hq
  have hd := translationIndexDepth_bits hH
  have hp : 2^translationIndexDepth H ≤ 2^(4*(L+2)) := Nat.pow_le_pow_right (by decide) hd
  have hi := translationIndexRows_bits hH (show q.1 ≤ 2^(4*(L+2)) by omega)
    (show q.2 ≤ 2^(4*(L+2)) by omega)
  intro row hr
  rcases List.mem_append.mp hr with hr | hr
  · exact (hrows row hr).mono (le_max_left _ _)
  · exact (hi row hr).mono (le_max_right _ _)

end SmallCover
