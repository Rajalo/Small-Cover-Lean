import SmallCover.Draft.FanRows

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

/-! Eliminate the interpolation parameter from a swept box. All
constraints are weak, so every boundary point survives elimination. -/
structure Test where
  slope : ℚ
  rhs : Row
def pair (i j : Test) : Row :=
  ⟨fun k => i.slope*j.rhs.coeff k-j.slope*i.rhs.coeff k,
    i.slope*j.rhs.bias-j.slope*i.rhs.bias⟩
def blank : Row := ⟨fun _ => 0,0⟩
variable {I : Type} (C : I → Test)
def projected : FMRow I → Row
  | .inl i => if (C i).slope = 0 then (C i).rhs else blank
  | .inr (i,j) => if 0 < (C i).slope ∧ (C j).slope < 0 then pair (C i) (C j) else blank

theorem blank_val (x : Space) : blank.atX x = 0 := by simp [blank,Row.atX]
theorem pair_val (i j : Test) (x : Space) :
    (pair i j).atX x = i.slope*j.rhs.atX x-j.slope*i.rhs.atX x := by
  simp only [Row.atX,pair,Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,mul_assoc,
    mul_add,Finset.mul_sum]
  ring

theorem project_iff [Fintype I] (x : Space) :
    (∀ r, 0 ≤ (projected C r).atX x) ↔
      ∃ t : ℝ, ∀ i, (C i).slope*t ≤ (C i).rhs.atX x := by
  let M : Matrix I (Fin (0+1)) ℝ := fun i _ => (C i).slope
  let b := fun i => (C i).rhs.atX x
  let g := fun _ : I => True
  let s := fun _ : I => false
  have aux : (∃ t : ℝ, ∀ i, (C i).slope*t ≤ (C i).rhs.atX x) ↔ MixedFeasible M b g s := by
    constructor
    · rintro ⟨t,z⟩
      exact ⟨fun _ => t,fun i _ => by simpa [Fin.sum_univ_succ,M,b,s,MixedLE] using z i⟩
    rintro ⟨y,w⟩
    exact ⟨y 0,fun i => by simpa [Fin.sum_univ_succ,M,b,s,MixedLE] using w i trivial⟩
  rw [aux,fourier_motzkin_step]
  have one (r : FMRow I) : 0 ≤ (projected C r).atX x ↔
      (fmActive M g r → 0 ≤ (fmRhs M b) r) := by
    rcases r with i|⟨i,j⟩
    · by_cases z : (C i).slope = 0 <;>
        simp [projected,z,blank_val,fmActive,fmRhs,M,g,b]
    by_cases z : 0 < (C i).slope ∧ (C j).slope < 0
    · simp [projected,z.1,z.2,pair_val,fmActive,fmRhs,M,g,b]
    rw [projected,if_neg z,blank_val]
    simp [fmActive,g,M]
    exact fun u v => (z ⟨u,v⟩).elim
  constructor
  · intro h
    refine ⟨0,fun r q => ?_⟩
    have e : fmStrict s r = false := by rcases r with i|⟨i,j⟩ <;> rfl
    simpa [e,MixedLE] using (one r).mp (h r) q
  rintro ⟨z,h⟩ r
  apply (one r).mpr
  intro q
  simpa using (h r q).le

def Test.sized (u : Test) (w : ℕ) := RatBits u.slope w ∧ u.rhs.sized w
theorem Row.sized.grow {r : Row} {w W : ℕ} (h : r.sized w) (le : w ≤ W) :
    r.sized W := ⟨fun i => (h.1 i).mono le,h.2.mono le⟩
theorem blank_size (w) : blank.sized w := ⟨fun _ => ratBits_zero w,ratBits_zero w⟩
theorem proj_size {w} (h : ∀ i, (C i).sized w) (r) :
    (projected C r).sized (w+w+(w+w)+1) := by
  rcases r with i|⟨i,j⟩
  · rw [projected];split
    · exact (h i).2.grow (by omega)
    exact blank_size _
  rw [projected];split
  · exact ⟨fun k => ((h i).1.mul ((h j).2.1 k)).sub ((h j).1.mul ((h i).2.1 k)),
      ((h i).1.mul (h j).2.2).sub ((h j).1.mul (h i).2.2)⟩
  exact blank_size _
end SmallCover.Draft.Stars.Fans

