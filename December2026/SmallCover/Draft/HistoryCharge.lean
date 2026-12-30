import SmallCover.Draft.HistoryTables
import SmallCover.Draft.HistoryTickets

/-! Binary work for the setup shared by the total and refined mass procedures. The table is built on realized labels. The scalar budget covers scans, sign tests, copying and integer arithmetic. -/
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

variable (F : Counter)
def rowCount (n t : ℕ) := 8+2*eCap n t
def rowWidth (W L : ℕ) := max L (256*W+84)
def moneyBits (n t L : ℕ) := bCap n t+4*(L+2)+t
def register (n t W L : ℕ) :=
  fmWidth (n+12) (localWidth W) + moneyBits n t L + rowWidth W L + eCap n t + 16
/-- One scan over the parameter forms, extended sign table and pairwise
incidences, with storage for every output bucket. Includes computing
interior by scanning cofaces, using a table of the input material bits. -/
def block (n t : ℕ) := 16384*(eCap n t+1)*(cellsCap n+1)^4*(bCap n t+1)^2
def bill (H W L : ℕ) (u : Bin A b w inside) :=
  F.time H (witnessBucketRows (H:=H) A b w inside u) +
    t*(singleWork A b W u.val.1 + bitCharge (register n t W L)
      (block n t * (1+checks A b w inside u)))
def work (H W L : ℕ) :=
  parametersWork A b w W +
  (∑ a ∈ rationalWitnessParameters A b w, activeWork A b W a) +
    bitCharge (register n t W L) (block n t) +
    ∑ u : Bin A b w inside, bill A b w inside F H W L u

def billBound (F : Counter) (n t W L : ℕ) :=
  cost F L (rowWidth W L) (rowCount n t) +
    t*(arrangementTime (n+12) (localWidth W) + bitCharge (register n t W L)
      (block n t * (1+2*(cellsCap n)^3)))
def workBound (F : Counter) (n t W L : ℕ) :=
  arrangementTime (eCap n t) (64*W+21) +
    pCap n t * arrangementTime (n+6) (localWidth W) +
    bitCharge (register n t W L) (block n t) +
    bCap n t * billBound F n t W L

theorem sum_cap {α : Type} {l : Finset α} {m k : ℕ} {c : α → ℕ} (hl : l.card ≤ m)
    (h : ∀ a ∈ l, c a ≤ k) : ∑ a ∈ l, c a ≤ m*k := by
  apply (sum_le_sum h).trans
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hl

include hf in
theorem bin_count : Fintype.card (Bin A b w inside) ≤ bCap n t := by
  unfold Bin
  rw [Fintype.card_coe]
  exact rationalWitnessBuckets_card A b w inside f hf

include hf in
theorem setup_cost (h : Bounded A b w W) (d : H ≤ 2^L) :
    work A b w inside F H W L ≤ workBound F n t W L := by
  have c1 : ∀ u : Bin A b w inside, bill A b w inside F H W L u ≤ billBound F n t W L := by
    intro u
    have g := witnessBucketRows_bits A b w inside u W L d h.planes h.bias h.points
    have c := count_cost F (L:=L) (W:=rowWidth W L) (R:=rowCount n t) d
      (witnessBucketRows_length (H:=H) A b w inside u) g
    obtain ⟨a,z,_⟩ := single_cost A b w inside hf h u
    unfold bill billBound
    exact Nat.add_le_add c (Nat.mul_le_mul_left t (Nat.add_le_add a
      (bitCharge_mono (le_refl (register n t W L)) (Nat.mul_le_mul_left (block n t) (Nat.add_le_add_left z 1)))))
  have c2 := sum_cap (l:=univ) (c:=bill A b w inside F H W L)
    ((Finset.card_univ (α:=Bin A b w inside)).le.trans (bin_count A b w inside hf)) (fun u _ => c1 u)
  have c3 := sum_cap (c:=activeWork A b W)
    (rationalWitnessParameters_card A b w f hf) (active_cost A b w hf h)
  unfold work workBound
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (parameter_cost A b w hf h) c3)
    (le_refl (bitCharge (register n t W L) (block n t)))) c2

include hf in
theorem refine_cost (h : Bounded A b w W) (d : H ≤ 2^L) (x : Point)
    (hx : ∀ k, RatBits (x k) W) :
    work A b (Fin.snoc w x) inside F H W L ≤ workBound F n (t+1) W L := by
  refine setup_cost A b _ inside hf F ⟨h.planes,h.bias,?_⟩ d
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]; exact hx
  rw [Fin.snoc_castSucc]; exact h.points j

include hf in
theorem result_bits (d : H ≤ 2^L) :
    result A b w inside F H ≤ 2^moneyBits n t L := by
  have a : Fintype.card (Bin A b w inside) ≤ 2^bCap n t :=
    (bin_count A b w inside hf).trans Nat.lt_two_pow_self.le
  unfold result Trials.total Trials.spend moneyBits
  rw [Finset.sum_map_toList,pow_add 2 (bCap n t+4*(L+2)) t,pow_add 2 (bCap n t) (4*(L+2)),mul_assoc]
  refine sum_cap ((Finset.card_univ (α:=Bin A b w inside)).le.trans a) ?_
  intro u _
  exact Nat.mul_le_mul (count_size F d _) (Nat.pow_le_pow_right (by decide) (power_le A b w inside u.val))

end SmallCover.Draft.History
