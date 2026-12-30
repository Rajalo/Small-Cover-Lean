import SmallCover.Draft.CountingCost

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Lattice
set_option maxHeartbeats 2000000

open Set Grid Events

open Ray
def polytope (R : Rows) : Set (Fin 4 → ℝ) :=
  {x | ∀ a ∈ R, ∑ i, (a.normal i:ℝ)*x i ≤ (a.bound:ℝ)}
def bounded (R : Rows) := ∃ k : ℝ, ∀ x ∈ polytope R, ∀ i, |x i| ≤ k
def lattice (R : Rows) := {x : Fin 4 → ℤ | (fun i => (x i:ℝ)) ∈ polytope R}

/-- Fixed-dimensional integer point counting for a bounded polytope
in inequality form, including empty and lower-dimensional polytopes. -/
structure Barvinok where
  run : Rows → Run ℕ
  constant : ℕ
  degree : ℕ
  correct : ∀ R, bounded R → (run R).val = (lattice R).ncard
  time : ∀ R, bounded R → ∀ B, (∀ a ∈ R, a.Bits B) →
    (run R).work ≤ constant*((R.length+2)*(B+2))^degree

def system (H : ℕ) (R : Rows) := translationBoundRows H ++ R
theorem boxed (H : ℕ) (R : Rows) : bounded (system H R) := by
  refine ⟨H,?_⟩
  intro x h i
  have u : x ∈ polytope (translationBoundRows H) :=
    fun a l => h _ (List.mem_append.mpr (Or.inl l))
  simp [polytope,translationBoundRows,Fin.sum_univ_succ] at u
  have lo := neg_le_neg u.2.1
  rw [abs_le]
  rcases u with ⟨a,t,z,b,r,c,v,w⟩
  fin_cases i
  · exact ⟨by change -(H:ℝ) ≤ x 0;linarith,t⟩
  · exact ⟨lo.trans b,z.trans t⟩
  · exact ⟨lo.trans c,r.trans t⟩
  exact ⟨lo.trans w,v.trans t⟩

theorem lattice_iff (x : Fin 4 → ℤ) (R : Rows) : x ∈ lattice R ↔ integerRowsHold R x := by
  simp only [lattice,polytope,mem_setOf_eq,integerRowsHold,IntegerRow4.holds]
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  exact_mod_cast Iff.rfl

theorem representation (H : ℕ) (R : Rows) :
    lattice (system H R) = rawTranslationVector '' (↑(rowCodeSet H R) : Set _) := by
  ext x
  obtain ⟨e,rfl⟩ := rawTranslationVectorEquiv.surjective x
  change rawTranslationVector e ∈ lattice (system H R) ↔ rawTranslationVector e ∈ rawTranslationVector '' (↑(rowCodeSet H R) : Set _)
  have i : Function.Injective rawTranslationVector := rawTranslationVectorEquiv.injective
  rw [i.mem_set_image,lattice_iff,system,integerRowsHold_append,translationBoundRows_correct]
  simp [rowCodeSet]

theorem appending {H L W : ℕ} {R : Rows} (l : H ≤ 2^L) (w : ∀ a ∈ R, a.Bits W) :
    ∀ a ∈ system H R, a.Bits (W+L) := by
  intro a v
  rcases List.mem_append.mp v with h|h
  · exact (translationBoundRows_bits H L l a h).mono (by omega)
  exact (w a h).mono (by omega)

namespace Barvinok
variable (B : Barvinok)
theorem exactCount : ExactCodeCounter (fun H R => (B.run (system H R)).val) := by
  intro H R
  dsimp only
  rw [B.correct _ (boxed _ _),representation,
    Set.ncard_image_of_injective _ (show Function.Injective rawTranslationVector from
      rawTranslationVectorEquiv.injective),Set.ncard_coe_Finset]

def counter : Counter where
  count H R := (B.run (system H R)).val
  exactCount := B.exactCount
  time H R := (B.run (system H R)).work + 256*(Nat.log 2 H + 1)
  C := B.constant + 256
  degree := B.degree + 1
  bounded := by
    intro H L W R h g
    have e : (system H R).length+2 = R.length+10 := by simp [system,translationBoundRows]
    have k := B.time _ (boxed H R) (W+L) (appending h g)
    rw [e] at k
    let z := (R.length+10)*(W+L+2)
    have p : 0 < z := by unfold z;positivity
    have a := Nat.log_mono_right (b:=2) h
    rw [Nat.log_pow (by decide : 1 < 2)] at a
    have u : Nat.log 2 H + 1 ≤ z := by unfold z;nlinarith
    rw [add_mul (B.constant)]
    exact Nat.add_le_add (k.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right p (Nat.le_succ _))))
      (Nat.mul_le_mul_left _ (u.trans (by simpa using Nat.pow_le_pow_right p (show 1 ≤ B.degree+1 by omega))))

end Barvinok
end SmallCover.Draft.Lattice

