import SmallCover.Draft.EventClosure
import SmallCover.Draft.DistrictSolver

/-! Lemma 38. Two spatial eliminations give rational affine events for an entire moving planar arrangement. A redundant third parameter permits reuse of the verified rational arrangement enumerator. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Grid Exchange
variable {J : Type} [Fintype J]
abbrev Param := Fin 3 → ℚ
abbrev Ev (J : Type) := FMRows 2 (J × Bool)
structure Template (J : Type) where
  row : Matrix J (Fin 2) ℚ
  bias : J → ℚ
  slope : Matrix J (Fin 3) ℚ

namespace Template
variable (T : Template J)
def planes (T : Template J) (j : J) : XY →L[ℝ] ℝ :=
  ∑ k, (T.row j k:ℝ) • ContinuousLinearMap.proj k
def rhs (T : Template J) (p : Param) : J → ℚ :=
  (∑ k, p k • (fun j => T.slope j k)) + T.bias
def offset (T : Template J) (p : Param) (j : J) : ℝ := T.rhs p j
def matrix (T : Template J) : Matrix (Ev J) (Fin 3) ℚ :=
  fun r k => signEvents T.row (fun j => T.slope j k) r
def biasE (T : Template J) := signEvents T.row T.bias
def key (T : Template J) := rationalLabelAt T.matrix T.biasE
omit [Fintype J] in
theorem normalized_event (p : Param) (r : Ev J) :
    T.key p r = affineSign (signEvents (fun j k => (T.row j k:ℝ)) (T.offset p) r) := by
  unfold offset
  rw [rational_signEvents_cast,← rationalSign_cast]
  simp only [rhs,map_add,map_sum,map_smul,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,key,rationalLabelAt,matrix,biasE]
  simp only [mul_comm]

theorem same_labels {p q} (e : T.key p = T.key q) :
    SameRealizedSigns T.planes (T.offset p) T.planes (T.offset q) := by
  have eq (j) (x : XY) : T.planes j x = ∑ k, (T.row j k:ℝ)*x k := by
    simp [planes,ContinuousLinearMap.sum_apply]
  intro σ
  have g (u) : (affineCell T.planes (T.offset u) σ).Nonempty ↔
      ∃ x : XY, ∀ j, (σ j).holds ((∑ k, (T.row j k:ℝ)*x k) + T.offset u j) := by
    simp only [Set.Nonempty,affineCell,Set.mem_setOf_eq,affineValue,eq]
  rw [g,g]
  exact signEvents_preserve_realized _ _ _ (fun r => by
    rw [← normalized_event,← normalized_event,e]) σ

def coefficients (T : Template J) (r : Ev J) : Point3 →L[ℝ] ℝ :=
  ∑ k, (T.matrix r k:ℝ) • coordinate3 k
omit [Fintype J] in
theorem coeff_exact (r : Ev J) (k : Fin 3) :
    T.coefficients r (spatialBasis k) = (T.matrix r k:ℝ) := by
  fin_cases k <;> simp [coefficients,Fin.sum_univ_succ,spatialBasis,coordinate3]

def reps (T : Template J) (r : Ev J) :=
  listedArrangementPoints Finset.univ.toList r T.matrix T.biasE

theorem representatives (r : Ev J) (p : Param) :
    ∃ q ∈ T.reps r, T.key q = T.key p := by
  have eq : spatialMatrix T.coefficients = fun i k => (T.matrix i k:ℝ) :=
    funext fun i => funext (T.coeff_exact i)
  obtain ⟨q,hq,labels⟩ := listedArrangementPoints_cover Finset.univ.toList r (by simp)
    T.matrix T.biasE T.coefficients T.coeff_exact (vectorPoint (fun k => (p k:ℝ)))
  have g (u : Param) (i) : affineSign (affineValue (T.coefficients i) (T.biasE i)
      (vectorPoint (fun k => (u k:ℝ)))) = T.key u i :=
    (AffineSign.holds_iff _ _).mp (rationalLabelAt_holds _ _ _ eq u i)
  exact ⟨q,hq,funext fun i => (g q i).symm.trans ((labels i).trans (g p i))⟩

theorem representative_bound (r : Ev J) :
    (T.reps r).card ≤ 4*(2*(2*Fintype.card J+1)^4+1)^3 := by
  apply (listedArrangementPoints_card _ _ _ _ _ T.coeff_exact).trans
  rw [Finset.length_toList,Finset.card_univ]
  have h : Fintype.card (Ev J) ≤ (2*Fintype.card J+1)^4 :=
    (Nat.le_succ _).trans (signEvents_card_bound (J:=J) 2)
  gcongr

theorem representative_bits (r : Ev J) (B : ℕ)
    (a : ∀ j k, RatBits (T.row j k) B) (b : ∀ j, RatBits (T.bias j) B)
    (s : ∀ j k, RatBits (T.slope j k) B) (p : Param) (hp : p ∈ T.reps r) :
    ∀ k, RatBits (p k) (616*(16*B+5)+248) := by
  have eq : rationalEventBits 2 B = 16*B+5 := by simp [rationalEventBits]; ring
  rw [← eq]
  exact listedArrangementPoints_bits _ _ T.matrix T.biasE _
    (fun i k => signEvents_bits T.row _ B a (fun j => s j k) i)
    (signEvents_bits _ _ _ a b) p hp

end Template

end SmallCover.Draft.Reuse
