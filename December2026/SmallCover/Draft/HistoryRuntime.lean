import SmallCover.Draft.HistoryCharge

/-! Expected fair-word generation time and deterministic work for any chosen bucket and rank. The upper bound is uniform, so averaging over the first ticket does not increase it. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.History
set_option maxHeartbeats 2200000

open Finset Lattice
variable {n t s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

open Ray
variable {W L : ℕ}

open Trials
variable (F : Counter)
def mean (m : ℕ) := (∑' j : ℕ, reject m ^ j) * (bitCharge (Nat.clog 2 m+1) (8*(Nat.clog 2 m+1)):ℝ)
def ticketTime (B : ℕ) := 2*bitCharge (B+1) (8*(B+1))
theorem mean_bound {m B : ℕ} (p : 0 < m) (e : m ≤ 2^B) : mean m ≤ ticketTime B := by
  have g := (Nat.le_pow_iff_clog_le (by decide : 1 < 2)).mp e
  have z : bitCharge (Nat.clog 2 m+1) (8*(Nat.clog 2 m+1)) ≤ bitCharge (B+1) (8*(B+1)) :=
    bitCharge_mono (by omega) (by omega)
  unfold mean ticketTime
  push_cast
  exact (mul_le_mul_of_nonneg_right (fair_ticket p).2.2.1.le (by positivity)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr z) (by norm_num))

def expected (H W L : ℕ) (u : Bin A b w inside) (j : ℕ) :=
  (work A b w inside F H W L:ℝ) +
    mean (result A b w inside F H) + mean (freq A b w inside F H u) +
    (unrankWork F H L (rowWidth W L) (witnessBucketRows (H:=H) A b w inside u) j:ℝ)
def drawTime (F : Counter) (n t W L : ℕ) :=
  workBound F n t W L + ticketTime (moneyBits n t L) + ticketTime (4*(L+2)) +
    unrankTime F L (rowWidth W L) (rowCount n t)

include hf in
theorem draw_cost (h : Bounded A b w W) (d : H ≤ 2^L) (u : Bin A b w inside)
    (pos : 0 < result A b w inside F H) (j : Fin (freq A b w inside F H u)) :
    expected A b w inside F H W L u j.val ≤ drawTime F n t W L := by
  have g := witnessBucketRows_bits A b w inside u W L d h.planes h.bias h.points
  have z := unrank_cost F d (witnessBucketRows_length (H:=H) A b w inside u) g j.val
  unfold expected drawTime
  push_cast
  exact add_le_add (add_le_add (add_le_add
    (Nat.cast_le.mpr (setup_cost A b w inside hf F h d))
    (mean_bound pos (result_bits A b w inside hf F d)))
    (mean_bound (Nat.zero_lt_of_lt j.isLt) (count_size F d _))) (Nat.cast_le.mpr z)

include hf in
theorem charged_history (h : Bounded A b w W) (d : H ≤ 2^L)
    (x : Point) (hx : ∀ i, RatBits (x i) W) :
    work A b w inside F H W L ≤ workBound F n t W L ∧
    work A b (Fin.snoc w x) inside F H W L ≤ workBound F n (t+1) W L ∧
    (result A b w inside F H:ℝ) = mass (rate (f:=f) (H:=H) b w inside) ∧
    (subtotal A b w inside F H x:ℝ) =
      hitMass (fun c : Code f b inside H => fun y => y ∈ encodedPiece c)
        (rate b w inside) (vectorPoint (fun k => (x k:ℝ))) ∧
    ∀ (u : Bin A b w inside), 0 < result A b w inside F H →
      ∀ j : Fin (freq A b w inside F H u),
        expected A b w inside F H W L u j.val ≤ drawTime F n t W L :=
  ⟨setup_cost A b w inside hf F h d,refine_cost A b w inside hf F h d x hx,
    result_exact A b w inside hf F H,subtotal_exact A b w inside hf F H x,
    draw_cost A b w inside hf F h d⟩

end SmallCover.Draft.History
