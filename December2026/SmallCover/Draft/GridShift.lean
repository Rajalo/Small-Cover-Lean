import SmallCover.Draft.ProjectionNormals
import SmallCover.RationalPlaneBits

/-! A common rational shift for an arbitrary mesh of rational affine frames. An intersection with any grid flat forces the restricted coordinate map to have full row rank. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

structure Frame where
  h : ℤ
  base : Vec
  a : Vec
  b : Vec
  pos : 0 < h

def weight (F : Frame) : ℤ :=
  |F.h| + ∑ i, (|F.h*F.a i| + |F.h*F.b i| + ∑ j, |F.h*minor2 F.a F.b i j|)
def radix {I : Type} [Fintype I] (M : I → Frame) : ℤ := 2 + ∑ i, weight (M i)
theorem weight_nonneg (F : Frame) : 0 ≤ weight F := by unfold weight; positivity

variable {I : Type} [Fintype I]
theorem radix_pos (M : I → Frame) : 0 < radix M :=
  add_pos_of_pos_of_nonneg (by decide) (Finset.sum_nonneg fun i _ => weight_nonneg (M i))

theorem radix_bounds (M : I → Frame) (k : I) :
    Bound (M k).h (radix M) (M k).a (M k).b := by
  let F := M k
  have hw : weight F < radix M := by
    have := Finset.single_le_sum (f:=fun i => weight (M i)) (fun i _ => weight_nonneg _)
      (Finset.mem_univ k)
    unfold radix
    change weight (M k) < _
    exact lt_of_le_of_lt this (lt_add_of_pos_left _ (by decide))
  let g := fun i => ∑ j, |F.h*minor2 F.a F.b i j|
  let f := fun i => |F.h*F.a i| + |F.h*F.b i| + g i
  have hg (i) : 0 ≤ g i := by unfold g; positivity
  have hf (i) : 0 ≤ f i := by unfold f; have := hg i; positivity
  have hi (i) : f i < radix M :=
    lt_of_le_of_lt ((Finset.single_le_sum (f:=f) (fun j _ => hf j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (abs_nonneg _))) hw
  change Bound F.h (radix M) F.a F.b
  refine ⟨lt_of_le_of_lt (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hf i)) hw,
    fun i => ?_,fun i => ?_,fun i j => ?_⟩
  · exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_right (hg i))) (hi i)
  · exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_left (abs_nonneg _))
      (le_add_of_nonneg_right (hg i))) (hi i)
  · have h : |F.h*minor2 F.a F.b i j| ≤ g i :=
      Finset.single_le_sum (f:=fun j => |F.h*minor2 F.a F.b i j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    exact lt_of_le_of_lt (h.trans (le_add_of_nonneg_left (by positivity))) (hi i)

def shift3 (D : ℤ) : Pt 3 := ![1/(D:ℝ),1/(D:ℝ)^2,1/(D:ℝ)^3]
def Transverse (F : Frame) (S : Set (Fin 3)) :=
  ∀ n, supported S n → orth n F.a = 0 → orth n F.b = 0 → ∀ j, n j = 0
def intersectsFlat (F : Frame) (S : Set (Fin 3)) (z : Vec) (p : Pt 3) :=
  ∃ u v : ℝ, ∀ i ∈ S, (F.h:ℝ)*(z i+p i) = (F.base i:ℝ) + u*F.a i + v*F.b i

theorem avoids_grid (F : Frame) {D : ℤ} (hd : 0 < D)
    (bd : Bound F.h D F.a F.b) (S : Set (Fin 3)) (z : Vec)
    (meet : intersectsFlat F S z (shift3 D)) : Transverse F S := by
  rintro n sn na nb j
  by_contra nz
  obtain ⟨m,sm,⟨i,mi⟩,ma,mb,small⟩ := small_normal bd n sn na nb ⟨j,nz⟩
  obtain ⟨u,v,h⟩ := meet
  have nz' : F.h*m 0 ≠ 0 ∨ F.h*m 1 ≠ 0 ∨ F.h*m 2 ≠ 0 := by
    have hne := mul_ne_zero F.pos.ne' mi
    fin_cases i
    · exact .inl hne
    · exact .inr (.inl hne)
    · exact .inr (.inr hne)
  have sum : (∑ k, (m k:ℝ)*(F.h*(z k+shift3 D k))) =
      (dotZ m F.base:ℝ) + u*(dotZ m F.a:ℝ) + v*(dotZ m F.b:ℝ) := by
    simp only [dotZ,Int.cast_sum,Int.cast_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases sk : k ∈ S
    · rw [h k sk]; ring
    · simp [sm k sk]
  rw [ma,mb] at sum
  let c := dotZ m F.base - F.h * dotZ m z
  apply generic_shift hd (small 0) (small 1) (small 2) nz' c
  have nn : (D:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have eq : ((F.h*m 0 * D^2 + F.h*m 1 * D + F.h*m 2:ℤ):ℝ) = ((c*D^3:ℤ):ℝ) := by
    dsimp [c,dotZ]
    simp [Fin.sum_univ_succ,shift3,dotZ] at sum
    field_simp at sum
    simp only [Fin.sum_univ_succ,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_pow]
    norm_num at sum ⊢
    apply mul_right_cancel₀ (pow_ne_zero 3 nn)
    linarith only [sum]
  exact_mod_cast eq

theorem mesh_shift (M : I → Frame) (k : I) (S : Set (Fin 3)) (z : Vec)
    (meet : intersectsFlat (M k) S z (shift3 (radix M))) : Transverse (M k) S :=
  avoids_grid _ (radix_pos M) (radix_bounds M k) S z meet

end SmallCover.Draft.Grid
