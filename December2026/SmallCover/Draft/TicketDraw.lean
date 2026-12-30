import SmallCover.Draft.TrialCertificate
import SmallCover.BucketCountQueries
import SmallCover.LatticeBits

/-! First-stage draws by integer prefix sums. Empty buckets are skipped, and the probability law includes all fair-word rejections. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Trials
set_option maxHeartbeats 2200000

open Finset
variable {B C : Type} [DecidableEq B]
def spend (w : B → ℕ) (l : List B) := (l.map w).sum
def chooseBucket (w : B → ℕ) : List B → ℕ → Option B
  | [], _ => none
  | b :: bs, t => if t < w b then some b else chooseBucket w bs (t-w b)

omit [DecidableEq B] in
theorem paid (w : B → ℕ) (l : List B) (t : ℕ) (ht : t < spend w l) :
    ∃ b ∈ l, chooseBucket w l t = some b ∧ 0 < w b := by
  induction l generalizing t with
  | nil => simp [spend] at ht
  | cons b l ih =>
    have h : t < w b + spend w l := by simpa [spend] using ht
    by_cases g : t < w b
    · exact ⟨b,by simp,by simp [chooseBucket,g],by omega⟩
    obtain ⟨a,ha,eq,hp⟩ := ih (t-w b) (by omega)
    exact ⟨a,by simp [ha],by simpa [chooseBucket,g] using eq,hp⟩

theorem spent (w : B → ℕ) (l : List B) (hl : l.Nodup) (b : B) :
    (∑ i ∈ range (spend w l), if chooseBucket w l i = some b then 1 else 0) =
      if b ∈ l then w b else 0 := by
  induction l with
  | nil => simp [spend]
  | cons a l ih =>
    obtain ⟨ha,hn⟩ := List.nodup_cons.mp hl
    rw [show spend w (a::l) = w a + spend w l by simp [spend],sum_range_add]
    have s : (∑ i ∈ range (w a), if chooseBucket w (a::l) i = some b then (1:ℕ) else 0) =
        if a = b then w a else 0 := by
      rw [sum_congr rfl (g:=fun _ => if a = b then 1 else 0)
        (fun i hi => by simp [chooseBucket,mem_range.mp hi])]
      split <;> simp
    rw [s]
    simp only [chooseBucket,Nat.not_lt.mpr (Nat.le_add_right _ _),if_false,Nat.add_sub_cancel_left]
    rw [ih hn]
    by_cases e : a = b
    · subst a; simp [ha]
    simp [e,Ne.symm e]

variable [Fintype B] [Fintype C] [Nonempty C]
def total (count power : B → ℕ) := spend (fun b => count b * 2^power b) univ.toList

omit [DecidableEq B] [Nonempty C] in
theorem total_eq (key : C → B) (count power : B → ℕ)
    (exactCount : ∀ b, count b = bucketCount key b) :
    (total count power:ℝ) = mass (fun c => power (key c)) := by
  have h : total count power = ∑ b, count b * 2^power b := by
    unfold total spend
    rw [Finset.sum_map_toList]
  rw [h,mass_eq_bucket_counts]
  simp [exactCount]

theorem word_law (key : C → B) (count power : B → ℕ)
    (exactCount : ∀ b, count b = bucketCount key b) (x : C) :
    let W := total count power
    let w := fun b => count b * 2^power b
    let n := count (key x)
    let copies : ℕ := ∑ i ∈ range W, if chooseBucket w univ.toList i = some (key x) then 1 else 0
    0 < W ∧ 0 < n ∧
      (copies:ℝ) * (∑' t : ℕ, reject W ^ t * (1/(2:ℝ)^Nat.clog 2 W)) *
        (∑' t : ℕ, reject n ^ t * (1/(2:ℝ)^Nat.clog 2 n)) =
      (doublingDistribution (fun y => power (key y))).mass x := by
  intro W w n copies
  have e : (W:ℝ) = mass (fun c => power (key c)) := total_eq key count power exactCount
  have hw : 0 < W := by exact_mod_cast (e.symm ▸ mass_pos (fun c => power (key c)) : (0:ℝ) < W)
  have hn : 0 < n := by unfold n; rw [exactCount]; exact bucketCount_key_pos key x
  have hc : copies = (n*2^power (key x):ℕ) := by
    simpa only [mem_toList,mem_univ,if_true] using spent w univ.toList (nodup_toList _) (key x)
  refine ⟨hw,hn,?_⟩
  rw [(fair_ticket hw).2.2.2,(fair_ticket hn).2.2.2,hc,e]
  change (↑(count (key x)*2^power (key x):ℕ):ℝ) * _ * (1/(count (key x):ℝ)) = _
  rw [exactCount,← bucket_draw_exact key power x]
  simp only [bucketDistribution,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  ring

end SmallCover.Draft.Trials
