import SmallCover.Draft.Fast

/-! Lemma 16. An integral normal with controlled entries for each proper coordinate projection. Both direction vectors may vanish, so the argument includes all faces. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

abbrev Vec := Fin 3 → ℤ
def minor2 (a b : Vec) (i j : Fin 3) := a i*b j-b i*a j
def orth (n : Fin 3 → ℝ) (a : Vec) := ∑ i, n i * (a i:ℝ)
def dotZ (n a : Vec) := ∑ i, n i * a i
def mark (i : Fin 3) (c : ℤ) : Vec := fun j => if i = j then c else 0
def supported {T : Type} [Zero T] (S : Set (Fin 3)) (n : Fin 3 → T) := ∀ j, j ∉ S → n j = 0

theorem dot_mark (i : Fin 3) (c : ℤ) (a : Vec) : dotZ (mark i c) a = c*a i := by
  simp [dotZ,mark,ite_mul]
theorem dot_add (n m a : Vec) : dotZ (n+m) a = dotZ n a + dotZ m a := by
  simp [dotZ,add_mul,Finset.sum_add_distrib]

def Bound (h D : ℤ) (a b : Vec) :=
  |h| < D ∧ (∀ i, |h*a i| < D) ∧ (∀ i, |h*b i| < D) ∧
    ∀ i j, |h*minor2 a b i j| < D

theorem other_nonzero (n : Fin 3 → ℝ) (a : Vec) (h : orth n a = 0)
    (i) (ni : n i ≠ 0) (ai : a i ≠ 0) :
    ∃ j, j ≠ i ∧ n j ≠ 0 ∧ a j ≠ 0 := by
  by_contra! c
  unfold orth at h
  rw [Finset.sum_eq_single i] at h
  · exact (mul_ne_zero ni (by exact_mod_cast ai : (a i:ℝ) ≠ 0)) h
  · intro j _ hj
    by_cases e : n j = 0
    · simp [e]
    simp [c j hj e]
  · simp

variable {h D : ℤ} {a b : Vec} {S : Set (Fin 3)}
def normalExists (S : Set (Fin 3)) (a b : Vec) (h D : ℤ) :=
  ∃ m : Vec, supported S m ∧ (∃ i, m i ≠ 0) ∧ dotZ m a = 0 ∧ dotZ m b = 0 ∧
    ∀ i, |h*m i| < D

theorem normal_pivot (bd : Bound h D a b) (n : Fin 3 → ℝ)
    (sup : supported S n) (na : orth n a = 0) (nb : orth n b = 0)
    (i) (ni : n i ≠ 0) (ai : a i ≠ 0) : normalExists S a b h D := by
  obtain ⟨j,ji,nj,_⟩ := other_nonzero n a na i ni ai
  have hd : 0 < D := (abs_nonneg h).trans_lt bd.1
  have si : i ∈ S := Classical.byContradiction fun g => ni (sup i g)
  have sj : j ∈ S := Classical.byContradiction fun g => nj (sup j g)
  by_cases deg : minor2 a b i j = 0
  · refine ⟨mark i (-a j) + mark j (a i),?_,⟨j,?_⟩,?_,?_,?_⟩
    · intro k hk
      simp [mark,show i ≠ k by rintro rfl; contradiction,show j ≠ k by rintro rfl; contradiction]
    · simp [mark,Ne.symm ji,ai]
    · rw [dot_add,dot_mark,dot_mark]; ring
    · rw [dot_add,dot_mark,dot_mark]; unfold minor2 at deg; linarith
    · intro k
      by_cases ik : i = k
      · subst k; simpa [mark,ji] using bd.2.1 j
      by_cases jk : j = k
      · subst k; simpa [mark,ik] using bd.2.1 i
      simp [mark,ik,jk,hd]
  have oc : orth n (minor2 a b i) = 0 := by
    have e : orth n (minor2 a b i) = a i*orth n b - b i*orth n a := by
      simp only [orth,minor2,Int.cast_sub,Int.cast_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [e,na,nb]; ring
  obtain ⟨k,kj,nk,dk⟩ := other_nonzero n _ oc j nj deg
  have ki : k ≠ i := by rintro rfl; apply dk; unfold minor2; ring
  have sk : k ∈ S := Classical.byContradiction fun g => nk (sup k g)
  refine ⟨mark i (minor2 a b j k) + mark j (minor2 a b k i) + mark k (minor2 a b i j),
    ?_,⟨k,?_⟩,?_,?_,?_⟩
  · intro l out
    simp [mark,show i ≠ l by rintro rfl; contradiction,show j ≠ l by rintro rfl; contradiction,
      show k ≠ l by rintro rfl; contradiction]
  · simp [mark,Ne.symm ki,Ne.symm kj,deg]
  · simp only [dot_add,dot_mark,minor2]; ring
  · simp only [dot_add,dot_mark,minor2]; ring
  · intro l
    by_cases x : i = l
    · subst l; simpa [mark,ji,ki] using bd.2.2.2 j k
    by_cases y : j = l
    · subst l; simpa [mark,x,kj] using bd.2.2.2 k i
    by_cases z : k = l
    · subst l; simpa [mark,x,y] using bd.2.2.2 i j
    simp [mark,x,y,z,hd]

theorem small_normal (bd : Bound h D a b) (n : Fin 3 → ℝ)
    (sup : supported S n) (na : orth n a = 0) (nb : orth n b = 0)
    (nz : ∃ i, n i ≠ 0) : normalExists S a b h D := by
  obtain ⟨i,ni⟩ := nz
  by_cases ai : a i ≠ 0
  · exact normal_pivot bd n sup na nb i ni ai
  by_cases bi : b i ≠ 0
  · have bd' : Bound h D b a := by
      refine ⟨bd.1,bd.2.2.1,bd.2.1,fun j k => ?_⟩
      rw [show minor2 b a j k = -minor2 a b j k by unfold minor2; ring,mul_neg,abs_neg]
      exact bd.2.2.2 j k
    obtain ⟨m,g,w,y,x,v⟩ := normal_pivot bd' n sup nb na i ni bi
    exact ⟨m,g,w,x,y,v⟩
  refine ⟨mark i 1,?_,⟨i,by simp [mark]⟩,by simp [dot_mark,not_not.mp ai],
    by simp [dot_mark,not_not.mp bi],?_⟩
  · intro j hj
    have : i ≠ j := by rintro rfl; exact ni (sup _ hj)
    simp [mark,this]
  · intro j
    have hd := (abs_nonneg h).trans_lt bd.1
    by_cases g : i = j <;> simp [mark,g,bd.1,hd]

end SmallCover.Draft.Grid
