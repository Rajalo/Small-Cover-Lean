import SmallCover.Draft.FanDimension
import SmallCover.Draft.FanHull

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

theorem proper (p : Triple) (u : drop D (pt (p 0)) (pt (p 1)))
    (v : drop D (pt (p 1)) (pt (p 2))) :
    ∃ j, faceNormal (tripleFrame p) j ≠ 0 := by
  by_contra! h
  let F := tripleFrame p
  let A := pt (p 0)
  let B := pt (p 1)
  let C := pt (p 2)
  have n : B ≠ A := fun e => u.2 (congrArg _ e.symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp n
  have nf : (F.h:ℝ) ≠ 0 := by exact_mod_cast F.pos.ne'
  have ea (j) : (F.a j:ℝ) = F.h*(B j-A j) := by
    dsimp [A,B,F,pt]
    linarith only [triple_equation p j 1 0,triple_equation p j 0 0]
  have eb (j) : (F.b j:ℝ) = F.h*(C j-A j) := by
    dsimp [A,C,F,pt]
    linarith only [triple_equation p j 0 1,triple_equation p j 0 0]
  have hz : (F.a i:ℝ) ≠ 0 := by rw [ea]; exact mul_ne_zero nf (sub_ne_zero.mpr hi)
  have m (j k : Fin 3) : minor2 F.a F.b j k = 0 := by
    have e0 : minor2 F.a F.b 1 2 = 0 := h 0
    have e1 : minor2 F.a F.b 2 0 = 0 := h 1
    have e2 : minor2 F.a F.b 0 1 = 0 := h 2
    unfold minor2 at *
    fin_cases j <;> fin_cases k <;> dsimp <;> linarith
  have eq : (F.a i:ℝ) • (C-A) = (F.b i:ℝ) • (B-A) := by
    funext j
    simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul]
    have me : (F.a i:ℝ)*F.b j = (F.b i:ℝ)*F.a j := by
      exact_mod_cast sub_eq_zero.mp (m i j)
    rw [eb j,ea j] at me
    apply mul_left_cancel₀ nf
    linarith
  have z : ((F.b i:ℝ) - F.a i) • (A-C) = (F.b i:ℝ) • (B-C) := by
    calc _ = (F.b i:ℝ) • (A-C) + (F.a i:ℝ) • (C-A) := by module
         _ = _ := by rw [eq];module
  obtain ⟨w,k⟩ := separated u v z
  apply hz
  linarith
end SmallCover.Draft.Stars.Fans
