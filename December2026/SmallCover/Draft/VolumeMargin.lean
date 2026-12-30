import SmallCover.Draft.TubeHull

/-! Numerical clearance without an optimization oracle. Nonzero lattice volumes have a certified gap and, on the construction box, each determinant changes at most 96 times the displacement in the last argument. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

def small (x : Space) := ∀ j, |x j| ≤ 2
theorem small_gap {a b : Space} (ha : small a) (hb : small b) (j) : |a j-b j| ≤ 4 :=
  (abs_sub _ _).trans (by linarith [ha j,hb j])

theorem vol_change {a b c x y : Space} {r : ℝ} (ha : small a) (hb : small b) (hc : small c)
    (e : near r x y) :
    |vol a b c x-vol a b c y| ≤ 96*r := by
  have m (i j) : |(b i-a i)*(c j-a j)| ≤ 16 := by
    rw [abs_mul]
    exact (mul_le_mul (small_gap hb ha _) (small_gap hc ha _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have n (i j k) :
      |((b i-a i)*(c j-a j)-(b j-a j)*(c i-a i))*(x k-y k)| ≤ 32*r := by
    rw [abs_mul]
    apply mul_le_mul _ (e k) (abs_nonneg _) (by norm_num)
    exact (abs_sub _ _).trans (by linarith [m i j,m j i])
  let f := fun i j k => ((b i-a i)*(c j-a j)-(b j-a j)*(c i-a i))*(x k-y k)
  have eq : vol a b c x-vol a b c y = f 1 2 0+f 2 0 1+f 0 1 2 := by unfold f vol; ring
  rw [eq]
  apply (abs_add_le _ _).trans
  have g (i j k) : |f i j k| ≤ 32*r := n i j k
  linarith [abs_add_le (f 1 2 0) (f 2 0 1),g 1 2 0,g 2 0 1,g 0 1 2]

theorem vol_scale_gap {D : ℤ} (hd : 0 < D) {a b c d : TripleZ}
    (hn : vol a b c d ≠ 0) :
    1 ≤ |vol (liftPoint D a) (liftPoint D b) (liftPoint D c) (liftPoint D d)| * (D:ℝ)^3 := by
  have eq : vol (liftPoint D a) (liftPoint D b) (liftPoint D c) (liftPoint D d) =
      ((vol a b c d:ℤ):ℝ)/(D:ℝ)^3 := by
    simp only [vol,liftPoint,Int.cast_sub,Int.cast_add,Int.cast_mul,← sub_div]
    ring
  rw [eq,abs_div,abs_of_pos (by positivity : (0:ℝ) < (D:ℝ)^3),
    div_mul_cancel₀ _ (by positivity)]
  have lo : 1 ≤ |vol a b c d| := by have := abs_pos.mpr hn; omega
  exact_mod_cast lo

variable {N : Type}
structure Margin (s : Finset N) (p : N → Space) (D : ℤ) : Prop where
  pos : 0 < D
  size : ∀ a ∈ s, small (p a)
  cut : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, b ≠ a → d ≠ a → d ≠ b → d ≠ c →
    ∃ z : Space, small z ∧ vol (p a) (p b) z (p c) = 0 ∧
      1 ≤ |vol (p a) (p b) z (p d)| * (D:ℝ)^3

theorem tag_margin [Numbering N] (s : Finset N) {B : ℤ} (hb : 0 < B) (f : N → TripleZ)
    (size : ∀ a ∈ s, small (tagged s B f a)) :
    Margin s (tagged s B f) (B*tagScale s) := by
  have pos : 0 < B*tagScale s := by unfold tagScale; positivity
  refine ⟨pos,size,?_⟩
  intro a ha b hb' c hc d hd ba da db dc
  by_cases hh : c = a ∨ c = b
  · refine ⟨liftPoint (B*tagScale s) (jitter (tagScale s) 0 0),?_,?_,?_⟩
    · intro i
      fin_cases i <;> norm_num [liftPoint,jitter,moment]
    · rcases hh with rfl|rfl
      · exact vol_left ..
      exact vol_second ..
    apply vol_scale_gap pos
    exact jitter_volume (scale_gt s) ⟨number_bound s a,number_bound s b,
      ⟨le_rfl,by positivity⟩,number_bound s d,number_ne hb' ha ba,
      (number_pos ha).ne,number_ne hd ha da,(number_pos hb').ne,number_ne hd hb' db,
      (number_pos hd).ne'⟩ _ _ _ _
  push_neg at hh
  refine ⟨_,size c hc,vol_third ..,?_⟩
  apply vol_scale_gap pos
  exact jitter_volume (scale_gt s) ⟨number_bound s a,number_bound s b,
    number_bound s c,number_bound s d,number_ne hb' ha ba,number_ne hc ha hh.1,
    number_ne hd ha da,number_ne hc hb' hh.2,number_ne hd hb' db,number_ne hd hc dc⟩ _ _ _ _

end SmallCover.Draft.Stars
