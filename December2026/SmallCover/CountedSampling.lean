import SmallCover.WordRamBounds

/-! Exact rank selection by binary subdivision with an interval-count oracle.
The program makes one count query per level, regardless of the number of
points. Uniform integer tickets give uniform output by the proved bijection.
The finite set is a specification only and is not an argument to the program. -/
namespace SmallCover

def intervalMembers (S : Finset ℕ) (lo hi : ℕ) : Finset ℕ :=
  S.filter (fun x => lo ≤ x ∧ x < hi)

def intervalCount (S : Finset ℕ) (lo hi : ℕ) : ℕ := (intervalMembers S lo hi).card

def selectByCounts (count : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | d+1, lo, ticket =>
    let mid := lo+2^d
    let leftCount := count lo mid
    if ticket < leftCount then selectByCounts count d lo ticket
    else selectByCounts count d mid (ticket-leftCount)

def selectCountCalls (count : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | d+1, lo, ticket =>
    let mid := lo+2^d
    let leftCount := count lo mid
    1 + if ticket < leftCount then selectCountCalls count d lo ticket
        else selectCountCalls count d mid (ticket-leftCount)

theorem selectCountCalls_eq (count : ℕ → ℕ → ℕ) (d lo ticket : ℕ) :
    selectCountCalls count d lo ticket = d := by
  induction d generalizing lo ticket with
  | zero => rfl
  | succ d ih => simp [selectCountCalls,ih,Nat.add_comm]

theorem intervalCount_split (S : Finset ℕ) {lo mid hi : ℕ}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    intervalCount S lo hi = intervalCount S lo mid + intervalCount S mid hi := by
  have he : intervalMembers S lo hi = intervalMembers S lo mid ∪ intervalMembers S mid hi := by
    ext x
    by_cases hx : x ∈ S <;> simp [intervalMembers,hx]
    omega
  have hd : Disjoint (intervalMembers S lo mid) (intervalMembers S mid hi) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [intervalMembers,Finset.mem_filter] at hx hy
    omega
  exact congrArg Finset.card he |>.trans (Finset.card_union_of_disjoint hd)

theorem intervalCount_one (S : Finset ℕ) (lo : ℕ) :
    intervalCount S lo (lo+1) = if lo ∈ S then 1 else 0 := by
  have he : intervalMembers S lo (lo+1) = if lo ∈ S then {lo} else ∅ := by
    ext x
    have hx : (lo ≤ x ∧ x < lo+1) ↔ x = lo := by omega
    by_cases h : lo ∈ S <;> simp [intervalMembers,hx,h,and_comm]
    · intro he; simpa only [he] using h
    · intro he; simpa only [he] using h
  simp only [intervalCount,he]
  split_ifs <;> simp

theorem selectByCounts_correct (S : Finset ℕ) (count : ℕ → ℕ → ℕ)
    (hcount : ∀ lo hi, count lo hi = intervalCount S lo hi)
    (d lo ticket : ℕ) (ht : ticket < intervalCount S lo (lo+2^d)) :
    let x := selectByCounts count d lo ticket
    x ∈ S ∧ lo ≤ x ∧ x < lo+2^d ∧ intervalCount S lo x = ticket := by
  induction d generalizing lo ticket with
  | zero =>
    simp only [pow_zero,intervalCount_one] at ht
    have hlo : lo ∈ S := by by_contra h; simp [h] at ht
    have hr : ticket = 0 := by simp [hlo] at ht; omega
    have he : intervalMembers S lo lo = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      have hb := (Finset.mem_filter.mp hx).2
      omega
    simp [selectByCounts,hlo,hr,intervalCount,he]
  | succ d ih =>
    have hh : lo+2^(d+1) = (lo+2^d)+2^d := by rw [pow_succ]; omega
    have hm : lo+2^d ≤ lo+2^(d+1) := by rw [hh]; exact Nat.le_add_right _ _
    have hsplit := intervalCount_split S (lo := lo) (mid := lo+2^d)
      (hi := lo+2^(d+1)) (Nat.le_add_right _ _) hm
    simp only [selectByCounts]
    split_ifs with hleft
    · have ht' : ticket < intervalCount S lo (lo+2^d) := by simpa only [hcount] using hleft
      obtain ⟨hx,hl,hu,hr⟩ := ih lo ticket ht'
      exact ⟨hx,hl,by omega,hr⟩
    · have ht' : ticket-count lo (lo+2^d) <
          intervalCount S (lo+2^d) ((lo+2^d)+2^d) := by
        rw [hcount] at hleft ⊢
        rw [hh] at ht hsplit
        omega
      obtain ⟨hx,hl,hu,hr⟩ := ih (lo+2^d) (ticket-count lo (lo+2^d)) ht'
      refine ⟨hx,by omega,by omega,?_⟩
      rw [intervalCount_split S (mid := lo+2^d) (by omega) hl,hr]
      rw [hcount] at hleft ⊢
      omega

def countedSelection (S : Finset ℕ) (count : ℕ → ℕ → ℕ)
    (hcount : ∀ lo hi, count lo hi = intervalCount S lo hi) (d lo : ℕ)
    (ticket : Fin (intervalCount S lo (lo+2^d))) : ↥(intervalMembers S lo (lo+2^d)) :=
  ⟨selectByCounts count d lo ticket.val,by
    have h := selectByCounts_correct S count hcount d lo ticket.val ticket.isLt
    exact Finset.mem_filter.mpr ⟨h.1,h.2.1,h.2.2.1⟩⟩

theorem countedSelection_injective (S : Finset ℕ) (count : ℕ → ℕ → ℕ)
    (hcount : ∀ lo hi, count lo hi = intervalCount S lo hi) (d lo : ℕ) :
    Function.Injective (countedSelection S count hcount d lo) := by
  intro r s h
  have hr := (selectByCounts_correct S count hcount d lo r.val r.isLt).2.2.2
  have hs := (selectByCounts_correct S count hcount d lo s.val s.isLt).2.2.2
  have he := congrArg Subtype.val h
  change selectByCounts count d lo r.val = selectByCounts count d lo s.val at he
  apply Fin.ext
  exact hr.symm.trans ((congrArg (intervalCount S lo) he).trans hs)

/-- Each point has exactly one ticket. This is an exact uniform sampler when
the ticket is uniform, with no dependence on the density of the finite set. -/
theorem countedSelection_bijective (S : Finset ℕ) (count : ℕ → ℕ → ℕ)
    (hcount : ∀ lo hi, count lo hi = intervalCount S lo hi) (d lo : ℕ) :
    Function.Bijective (countedSelection S count hcount d lo) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨countedSelection_injective S count hcount d lo,by simp [intervalCount]⟩

/-- Rejection from ceil(log2 N) unbiased bits accepts with probability greater
than one half. This integer bound supplies the usual less-than-two-trials
argument; it does not implement a source of random machine words. -/
theorem ticket_power_bounds (N : ℕ) (hN : 0 < N) :
    N ≤ 2^Nat.clog 2 N ∧ 2^Nat.clog 2 N < 2*N := by
  refine ⟨Nat.le_pow_clog (by decide) N,?_⟩
  by_cases h1 : N = 1
  · simp [h1]
  · have hn : 1 < N := by omega
    have hp := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    have hd := Nat.clog_pos (by decide : 1 < 2) hn
    have he : Nat.clog 2 N = (Nat.clog 2 N).pred+1 := (Nat.succ_pred_eq_of_pos hd).symm
    rw [he,pow_succ]
    omega

end SmallCover
