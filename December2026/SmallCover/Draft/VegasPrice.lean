import SmallCover.Draft.VegasTables
import SmallCover.Draft.VegasGlobal
import SmallCover.Draft.MeshCover
import SmallCover.Draft.CountingInput

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

open Scheme Scan

/-! One flat array per arrangement. Tabulate incidence and interior,
then run dense transitive closure per candidate and scan the missed
rows. Include copying the component identifier and rational translation.
The verifier never iterates over all translation codes. -/
def batch (n : ℕ) := rate n * localBudget n
def tableFee (r v a : ℕ) :=
  arrangementTime r v + bitCharge (fmWidth r v)
    (4096*(r+1)*(a+1)^4)
def checkFee (n B : ℕ) :=
  let r := planes n (batch n)
  (reading n+1)*tableFee r (digits n B) (items r)

def drawFee (F : Counter) (n B : ℕ) :=
  ∑ t ∈ Finset.range (limit n B + 1), overall F n t B (size n B)
def price (F : Counter) (n B : ℕ) :=
  checkFee n B + (batch n+1)*drawFee F n B
def setupFee (F : Counter) (n B cells : ℕ) :=
  prepareTime n B + (cells+1) * (localBudget n+1) * (checkFee n B+drawFee F n B+1)

def bill (F : Counter) (e : Live M B) : ℝ :=
  (setupFee F n B (scan (meshLo M) (meshHi M)).card:ℝ) +
    (∑' t, activity e t)*(price F n B:ℝ)

omit [NeZero n] in
theorem used (i : Guess n) : amount i ≤ batch n := Nat.mul_le_mul_left _ (cap i)
omit [NeZero n] in
theorem fee_for (F : Counter) {t : ℕ} (h : t ≤ limit n B) :
    overall F n t B (size n B) ≤ drawFee F n B :=
  Finset.single_le_sum (f:=fun j => overall F n j B (size n B))
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

omit [NeZero n] in
theorem flat {r a : ℕ} (v : ℕ) (p : r ≤ planes n (batch n)) (u : a ≤ items r) :
    (reading n+1)*tableFee r v a ≤
      (reading n+1)*tableFee (planes n (batch n)) v (items (planes n (batch n))) := by
  have z : a ≤ items (planes n (batch n)) := u.trans (by unfold items; gcongr)
  unfold tableFee arrangementTime fmWidth visits fmBlock bitCharge
  gcongr

omit [NeZero n] in
theorem table_price {s : ℕ} {b : Fin n → ℚ} {g : Sample} {c : Fin s → Sample}
    (p : s ≤ batch n) (u : TableBound M B b g c) :
    let R := arrange (RationalVerifier.rows n s) (RationalVerifier.seed n s)
      (rationalCoverMatrix (ratA M)) (rationalCoverOffsets b g c) (digits n B)
    (reading n+1) * (R.work + bitCharge (fmWidth (planes n s) (digits n B))
      (4096*(planes n s+1)*(R.val.card+1)^4)) ≤ checkFee n B := by
  intro R
  exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right u.1 _)).trans
    (flat _ (by unfold planes; omega) u.2.1)

omit [NeZero n] in
theorem per_trial (F : Counter) (i : Guess n) {t : ℕ} (h : t ≤ limit n B) :
    checkFee n B + (amount i+1)*overall F n t B (size n B) ≤ price F n B :=
  Nat.add_le_add_left (Nat.mul_le_mul (Nat.succ_le_succ (used i)) (fee_for F h)) _

def allocation (F : Counter) (n B k : ℕ) :=
  setupFee F n B ((2*k+2)^3) + trials n B (8*k)*price F n B

theorem ledger (F : Counter) (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
    (conn : IsPreconnected (interior P)) (e : Live M B) {O : Whole} (hc : placement P O) :
    bill F e ≤ (allocation F n B O.card:ℝ) := by
  have box : Covers (fun u x => x ∈ unitCube u.1) P O := by
    intro x hx
    obtain ⟨u,h,m⟩ := hc.2 x hx
    exact ⟨u,h,completePiece_subset_cube _ _ _ m⟩
  have a := mesh_scan_size T co conn O Prod.fst box
  have b := zone_count T co inc hc
  have q : setupFee F n B (scan (meshLo M) (meshHi M)).card ≤ setupFee F n B ((2*O.card+2)^3) := by
    unfold setupFee; gcongr
  have k : trials n B (zones M).card ≤ trials n B (8*O.card) := by unfold trials; gcongr
  unfold bill allocation
  rw [Nat.cast_add,Nat.cast_mul]
  exact add_le_add (Nat.cast_le.mpr q)
    (mul_le_mul_of_nonneg_right ((all_trials e).2.1.trans (Nat.cast_le.mpr k)) (Nat.cast_nonneg _))

end SmallCover.Draft.Vegas

