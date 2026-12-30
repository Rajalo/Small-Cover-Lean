import SmallCover.Draft.ExpandRecords

/-! The minimum is taken on binary counts before any expansion. The same shift is compared with every real benchmark. The work of expansion is proportional to the number of output records. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template
variable {W : Type} {n B M q K U : ℕ} {E : Fin n → Edge} {η : ℝ}
    (F : Counter)

def score (E : Fin n → Edge) (B q : ℕ) (R : Shift M → Records n M q W) (s : Shift M) :=
  fee F E B q s (R s)

def release (F : Counter) (E : Fin n → Edge) (B q : ℕ) (s : Shift M) (R : Records n M q W) :=
  readWork (model E B q s) F (frame B M) (startKey n M q) R (B+M+2) (eventWidth B M q)

def report (E : Fin n → Edge) (B q K : ℕ) (s : Shift M) (R : Records n M q W)
    (legal : Set XY → Prop) (X : Set XY) (get : At W → Set XY)
    (bench : ∀ k : ℕ, (Fin k → XY) → Prop) (η : ℝ) :=
  let T := model E B q s
  let keys := T.live F (frame B M) (startKey n M q)
  let j := linesSize n M q
  let L := expand F E B q s R
  let count := fee F E B q s R
  keys.card ≤ keyCap j ∧ (∀ k ∈ keys, (R k).card ≤ K) ∧
    count < 2^(blockSize j (B+M+2) K) ∧
    L.Nodup ∧ L.length = count ∧ sound X legal L.toFinset get ∧
    release F E B q s R ≤ count * perJob F j (B+M+2) (eventWidth B M q) ∧
    ∀ k u, bench k u → (count:ℝ) ≤ (1+η)*k

theorem count_fits (E : Fin n → Edge) (B q K : ℕ) (s : Shift M) (R : Records n M q W)
    (size : ∀ k ∈ (model E B q s).live F (frame B M) (startKey n M q), (R k).card ≤ K) :
    fee F E B q s R < 2^(blockSize (linesSize n M q) (B+M+2) K) := by
  have h := total_bound (model E B q s) F _ _ R (L:=B+M+2) le_rfl size
  rw [lines_count] at h
  let j := linesSize n M q
  apply lt_of_le_of_lt h
  rw [blockSize,pow_succ,pow_add,pow_add]
  have a := (Nat.lt_two_pow_self (n:=keyCap j)).le
  have b := (Nat.lt_two_pow_self (n:=K)).le
  exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_right _ a) b)
    (lt_mul_of_one_lt_right (by positivity) (by decide))

theorem buy (he : EdgeHeight E B) (m : 0 < M) (p : 0 < η) (le : η ≤ 1) (a : 8 ≤ η*M)
    (X : Set XY) (legal : Set XY → Prop) (bench : ∀ k : ℕ, (Fin k → XY) → Prop)
    (R : Shift M → Records n M q W) (get : Shift M → At W → Set XY)
    (solve : Shift M → Word n M q → ℕ)
    (work : ∀ s, recordCost F E B q K s (solve s) ≤
      shiftTime F (linesSize n M q) (B+M+2) (eventWidth B M q) K U)
    (size : ∀ s k, k ∈ (model E B q s).live F (frame B M) (startKey n M q) → (R s k).card ≤ K)
    (cover : ∀ s, sound X legal
      (printed (frameTiles (frame B M)) (loadRow E B q s (R s))) (get s))
    (compare : ∀ k u, bench k u → ∀ s, ∀ t ∈ frameTiles (frame B M),
      ((loadRow E B q s (R s) t).card:ℝ) ≤ (1+η/4)*(touch u s t).card) :
    let s := purchase m (score F E B q R)
    costAll F E B q K solve ≤ wholeTime F n B M q K U ∧
    (∀ w, score F E B q R w < 2^(blockSize (linesSize n M q) (B+M+2) K)) ∧
    report F E B q K s (R s) legal X (get s) bench η := by
  intro s
  let T := model E B q s
  let H := frame B M
  let r := startKey n M q
  obtain ⟨len,expEq,nd⟩ := expand_eq F E B q s (R s)
  have ks := T.live_bound F H r
  rw [lines_count] at ks
  refine ⟨charge_all F solve work,fun w => count_fits F E B q K w _ (size w),
    ks,size s,count_fits F E B q K s _ (size s),nd,len,expEq.symm ▸ cover s,?_,?_⟩
  · have g := read_time T F H r (R s) (L:=B+M+2) le_rfl (model_bits he (shift_ok s) q)
    rw [lines_count] at g
    exact g
  intro k u hu
  exact chosen_ratio p le a (frameTiles H) (fun w t => (loadRow E B q w (R w) t).card)
    (score F E B q R) (fun w => fee_exact F E B q w _) u (compare k u hu)
    (purchase_best m _)

end SmallCover.Draft.Scheme
