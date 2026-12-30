import SmallCover.Draft.VegasSample

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 350000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 1024

/-! Finite batch of all integer guesses. This variant trades an
extra polynomial in n for a deterministic schedule. Each trial sequence
has its own fresh weights. Return the smallest accepting index. -/

variable {X C : Type} [Fintype C] {n : ℕ}

abbrev Stage (hit : C → X → Prop) (D : Set X) (i : Guess n) :=
  SamplingState hit D (number i) (amount i)

def fuel (C : Type) [Fintype C] (i : Guess n) := 8*number i*rounds C

variable {hit : C → X → Prop} {D : Set X}
def passed (i : Guess n) (s : Stage hit D i) : Bool :=
  match s with
  | .inl _ => true
  | .inr _ => false

def chosen (i : Guess n) (s : Stage hit D i) : Finset C :=
  match s with
  | .inl w => w.val
  | .inr _ => ∅

def select (S : ∀ i : Guess n, Stage hit D i) : Finset C :=
  let W := Finset.univ.filter (fun i => passed i (S i))
  if h : W.Nonempty then chosen (W.min' h) (S _) else ∅

def finished (S : ∀ i : Guess n, Stage hit D i) :=
  ∀ i, samplingRank (fuel C i) (S i) = 0

theorem result_at (i : Guess n) (s : Stage hit D i) (ok : passed i s = true) :
    Covers hit D (chosen i s) ∧ (chosen i s).card ≤ amount i := by
  cases s with
  | inl w => exact ⟨w.property.2,w.property.1⟩
  | inr _ => contradiction

variable [Nonempty C]

theorem selected (S : ∀ i : Guess n, Stage hit D i) (d : finished S) {k : ℕ}
    (p : 0 < k) (b : k ≤ localBudget n)
    (O : Finset C) (h : Covers hit D O) (c : O.card ≤ k) :
    Covers hit D (select S) ∧ (select S).card ≤ rate n*k := by
  let j : Guess n := ⟨k-1,by omega⟩
  have e : number j = k := Nat.sub_add_cancel p
  have posC := Fintype.card_pos (α:=C)
  have z : 0 < rounds C := Nat.clog_pos (by decide) (by omega)
  have m : Fintype.card C ≤ 2^rounds C :=
    (by omega : Fintype.card C ≤ 2*Fintype.card C).trans (Nat.le_pow_clog (by decide) _)
  obtain ⟨w,q⟩ := samplingRank_zero_is_cover hit D (number j) (rounds C) (amount j)
    (pos j) z m O h (c.trans_eq e.symm) (S j) (d j)
  let W := Finset.univ.filter (fun i => passed i (S i))
  have mem : j ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [q];rfl⟩
  have ne : W.Nonempty := ⟨j,mem⟩
  have sufficient (u : Guess n) (hu : u ∈ W) (le : u ≤ j) :
      Covers hit D (chosen u (S u)) ∧ (chosen u (S u)).card ≤ rate n*k := by
    have a := result_at u (S u) (Finset.mem_filter.mp hu).2
    have b : u.val ≤ j.val := le
    have l : number u ≤ k := (Nat.succ_le_succ b).trans_eq e
    exact ⟨a.1,a.2.trans (Nat.mul_le_mul_left _ l)⟩
  unfold select
  dsimp only
  split
  · rename_i t
    exact sufficient (W.min' t) (W.min'_mem t) (W.min'_le j mem)
  · contradiction

variable (hit D) (i : Guess n) (V : SampleVerifier hit D (amount i))

def tail (t : ℕ) : ℝ :=
  survival samplingDraw (samplingNext hit D (number i) (amount i) V)
    (samplingRank (fuel C i)) t (initialSamplingState hit D (number i) (amount i))

theorem probability (tr : CubicTraceBound hit D 6912 n) (s : Stage hit D i) :
    1/2 ≤ prob (samplingDraw s) (samplingGood hit D (number i) (amount i) V s) := by
  cases s with
  | inl w =>
    change 1/2 ≤ prob (samplingDraw (.inl w)) (fun _ => True)
    rw [prob_true]
    norm_num
  | inr a =>
    have b := prob_mono (iid (doublingDistribution a.val.2) (Fin (amount i)))
      (fun sample h => rejected_sample_is_bad hit D (number i) (amount i) (pos i)
        a.val.2 V sample h)
    have q := b.trans (failure hit D i _ tr)
    rw [prob_compl] at q
    change 1/2 ≤ prob (iid (doublingDistribution a.val.2) (Fin (amount i)))
      (TrialProgress hit D (number i) (amount i) a.val.2 V)
    linarith

theorem trial_bound (tr : CubicTraceBound hit D 6912 n) :
    Summable (tail hit D i V) ∧ (∑' t, tail hit D i V t) ≤ 2*(fuel C i:ℝ) ∧
      Filter.Tendsto (tail hit D i V) Filter.atTop (𝓝 0) := by
  have g := rank_drop_of_progress samplingDraw (samplingNext hit D (number i) (amount i) V)
    (samplingRank (fuel C i)) (samplingGood hit D (number i) (amount i) V)
    (samplingRank_mono _ _ _ _ _ _) (samplingRank_progress _ _ _ _ _ _)
    (fun s _ => probability hit D i V tr s)
  exact adaptive_expected_trials_le _ _ _ g (initialSamplingState hit D (number i) (amount i))

end SmallCover.Draft.Vegas

