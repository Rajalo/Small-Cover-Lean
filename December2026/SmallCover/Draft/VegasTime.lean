import SmallCover.Draft.VegasZones

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

/-! Sum the survival probabilities over all independent launches.
The sum bounds the chance that any job is unfinished even if the
launches are coupled. Its series is the expected total trial count. -/

def limit (n B : ℕ) := 8*localBudget n*roundLimit n B

theorem fuel_le (M : Fin n → Triple) (B : ℕ) (z : Grid3) (i : Guess n) :
    fuel (label M B z) i ≤ limit n B :=
  Nat.mul_le_mul (Nat.mul_le_mul_left _ (cap i)) (bounded_rounds M B z)

abbrev Live (M : Fin n → Triple) (B : ℕ) :=
  ∀ z : zones M, Nonempty (label M B z)

abbrev Index (M : Fin n → Triple) := ↥(zones M) × Guess n

variable (e : Live M B)

def lives (e : Live M B) (j : Index M) :=
  letI := e j.1
  tail (hits M B j.1) (demand M j.1) j.2 (verify M B j.1 j.2)

def activity (e : Live M B) (t : ℕ) := ∑ j : Index M, lives e j t

theorem positive (j : Index M) (t : ℕ) : 0 ≤ lives e j t := by
  letI := e j.1
  exact survival_nonneg samplingDraw (samplingNext _ _ _ _ (verify M B j.1 j.2))
    (samplingRank (fuel (label M B j.1) j.2)) t (initialSamplingState _ _ _ _)

theorem one (j : Index M) (t : ℕ) :
    ∑ k ∈ Finset.range t, lives e j k ≤ ((2*limit n B:ℕ):ℝ) := by
  letI := e j.1
  obtain ⟨a,b,_⟩ := trial_bound _ _ j.2 (verify M B j.1 j.2) (patterns M B j.1)
  apply (a.sum_le_tsum (Finset.range t) (fun k _ => positive e j k)).trans
  exact b.trans (by exact_mod_cast Nat.mul_le_mul_left 2 (fuel_le M B j.1 j.2))

def trials (n B cells : ℕ) := cells*localBudget n*(2*limit n B)

theorem all_trials (e : Live M B) : Summable (activity e) ∧
    (∑' t, activity e t) ≤ (trials n B (zones M).card:ℝ) ∧
    Filter.Tendsto (activity e) Filter.atTop (𝓝 0) := by
  have g (t) : 0 ≤ activity e t := Finset.sum_nonneg fun j _ => positive e j t
  have h (t) : ∑ k ∈ Finset.range t, activity e k ≤ (trials n B (zones M).card:ℝ) := by
    unfold activity
    rw [Finset.sum_comm]
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun j _ => one e j t)).trans
    simp [Index,Guess,trials,nsmul_eq_mul]
  have r := summable_of_sum_range_le g h
  exact ⟨r,r.tsum_le_of_sum_range_le h,r.tendsto_atTop_zero⟩

end SmallCover.Draft.Vegas
