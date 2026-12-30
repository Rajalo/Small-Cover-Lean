import SmallCover.Draft.Windows
import Mathlib.Data.Int.Interval

/-! Section 4. Choice-independent termination potential, count guarantee,
generic shift arithmetic, locality and listing bounds. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
variable {d b : ℕ} {P : Set (Pt d)} {O S T : Finset (Set (Pt d))}

def unpaid (O S : Finset (Set (Pt d))) := O.filter fun A => ¬ A ⊆ covered S

theorem progress (old : ∀ A ∈ O, Good P b A) (cov : P ⊆ covered O)
    {x : Pt d} (hx : x ∈ interior P ∩ off d) (miss : x ∉ covered S) :
    (unpaid O (S ∪ batch P b x)).card < (unpaid O S).card := by
  obtain ⟨A,hA,hxa⟩ := Set.mem_iUnion₂.mp (cov (interior_subset hx.1))
  obtain ⟨B,hB,hbat⟩ := rounded_job (old A hA)
  have paid : A ⊆ covered (S ∪ batch P b x) := fun _ ha =>
    Set.mem_iUnion₂.mpr ⟨B,Finset.mem_union_right _ (hbat x hxa hx),hB ha⟩
  apply Finset.card_lt_card
  constructor
  · intro C hC
    obtain ⟨hc,hn⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_filter.mpr ⟨hc,fun h => hn (h.trans (covered_mono Finset.subset_union_left))⟩
  · intro h
    exact (Finset.mem_filter.mp (h (Finset.mem_filter.mpr ⟨hA,fun h => miss (h hxa)⟩))).2 paid

theorem every_run (run : Run P b S T) (old : ∀ A ∈ O, Good P b A)
    (cov : P ⊆ covered O) (init : ∀ A ∈ S, Good P ((b : ℝ)+1) A) :
    P ⊆ covered T ∧ (∀ A ∈ T, Good P ((b : ℝ)+1) A) ∧
      T.card ≤ S.card + (b+1)^d * (unpaid O S).card := by
  induction run with
  | done h => exact ⟨h,init,Nat.le_add_right _ _⟩
  | @step S T x hx miss _ ih =>
    obtain ⟨h,g,hc⟩ := ih (fun A ha => (Finset.mem_union.mp ha).elim (init A) (batch_good hx))
    refine ⟨h,g,hc.trans ?_⟩
    have hprog := progress old cov hx miss
    have hsize := (Finset.card_union_le S (batch P b x)).trans
      (Nat.add_le_add_left (batch_card P b x) _)
    have hmul := Nat.mul_le_mul_left ((b+1)^d) (Nat.succ_le_of_lt hprog)
    rw [Nat.mul_succ] at hmul
    omega

theorem fast3 {P : Set (Pt 3)} {O : Finset (Set (Pt 3))}
    (reg : closure (interior P) = P) (old : ∀ A ∈ O, Good P b A)
    (cov : P ⊆ covered O) :
    (∃ T, Run P b ∅ T) ∧ ∀ T, Run P b ∅ T →
       P ⊆ covered T ∧ (∀ A ∈ T, Good P ((b:ℝ)+1) A) ∧ T.card ≤ (b+1)^3 * O.card := by
  obtain ⟨T,ht,_⟩ := greedy reg old cov
  refine ⟨⟨T,ht⟩,?_⟩
  intro R hr
  obtain ⟨hc,hg,hs⟩ := every_run hr old cov (by simp)
  simp only [Finset.card_empty,zero_add] at hs
  exact ⟨hc,hg,hs.trans (Nat.mul_le_mul_left _ (Finset.card_filter_le _ _))⟩

theorem side {ε : ℝ} (hp : 0 < ε) (hb : 1/ε ≤ (b:ℝ)) (hb' : 0 < b) :
    ((b:ℝ)+1)/b ≤ 1+ε := by
  rw [div_le_iff₀ hp] at hb
  rw [div_le_iff₀ (by positivity : 0 < (b:ℝ))]
  nlinarith

/-- Multiplication by D³ clears (1/D,1/D²,1/D³). Successive
remainders handle all signs of the input normal. -/
theorem digit {D x y : ℤ} (hd : 0 < D) (hx : |x| < D) (h : x+D*y=0) :
    x = 0 ∧ y = 0 := by
  obtain ⟨l,r⟩ := abs_lt.mp hx
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · have hn := mul_le_mul_of_nonneg_left (show y ≤ -1 by omega) hd.le
    nlinarith
  · simp_all
  · have hn := mul_le_mul_of_nonneg_left (show 1 ≤ y by omega) hd.le
    nlinarith

theorem generic_shift {D x y z : ℤ} (hd : 0 < D)
    (hx : |x| < D) (hy : |y| < D) (hz : |z| < D) (ne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (c : ℤ) : x*D^2 + y*D + z ≠ c*D^3 := by
  intro he
  obtain ⟨hz',ha⟩ := digit (y := y+D*(x-D*c)) hd hz (by linarith)
  obtain ⟨hy',hb⟩ := digit (y := x-D*c) hd hy ha
  obtain ⟨hx',_⟩ := digit (y := -c) hd hx (by linarith)
  simp [hx',hy',hz'] at ne

theorem neighbor {k i j u v : ℤ} (hk : 0 < k) (hu : u*k ≤ i) (hu' : i < (u+1)*k)
    (hv : v*k ≤ j) (hv' : j < (v+1)*k) (h : |i-j| ≤ k) : |u-v| ≤ 1 := by
  rw [abs_le] at h ⊢
  constructor
  · by_contra! he
    have ha : u+2 ≤ v := by omega
    nlinarith [mul_le_mul_of_nonneg_right ha hk.le]
  · by_contra! he
    have ha : v+2 ≤ u := by omega
    nlinarith [mul_le_mul_of_nonneg_right ha hk.le]

theorem parity {u v : ℤ} (h : |u-v| ≤ 1) (hc : u%2 = v%2) : u = v := by
  rw [abs_le] at h
  omega

theorem radius (n : ℕ) (color : ℕ → Fin 8) (x : ℕ → ℤ)
    (desc : ∀ i < n, color (i+1) < color i)
    (near : ∀ i < n, |x (i+1)-x i| ≤ 1)
    (a z : ℤ) (start : |x 0-a| ≤ 1) (stop : |z-x n| ≤ 1) :
    n ≤ 7 ∧ |z-a| ≤ 9 := by
  have path : ∀ j ≤ n, (color j).val+j ≤ (color 0).val ∧ |x j-a| ≤ (j:ℤ)+1 := by
    intro j
    induction j with
    | zero => intro _; simpa using start
    | succ j ih =>
      intro hj
      obtain ⟨hc,hd⟩ := ih (by omega)
      have hcol := desc j hj
      have hnear := near j hj
      rw [abs_le] at hd hnear
      rw [abs_le]
      omega
  obtain ⟨h1,h2⟩ := path n le_rfl
  rw [abs_le] at h2 stop
  rw [abs_le]
  omega

/-- Every prefix of visits is covered by the jobs already queued. -/
theorem listing {J W : Type*} [DecidableEq W] (jobs : Finset J) (visits : Finset W)
    (blocks : J → Finset W) (cover : visits ⊆ jobs.biUnion blocks)
    (cap : ∀ j ∈ jobs, (blocks j).card ≤ 27) :
    visits.card ≤ 27*jobs.card ∧ visits.card / 27 ≤ jobs.card := by
  have h : visits.card ≤ 27*jobs.card := calc
    _ ≤ _ := Finset.card_le_card cover
    _ ≤ _ := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ jobs, 27 := Finset.sum_le_sum cap
    _ = _ := by simp [Nat.mul_comm]
  omega
end SmallCover.Draft.Grid
