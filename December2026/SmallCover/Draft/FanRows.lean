import SmallCover.Draft.FanMesh
import SmallCover.Draft.ArrangementCost

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

/-- An affine inequality is satisfied when its value is nonnegative. -/
structure Row where
  coeff : Fin 3 → ℚ
  bias : ℚ
def Row.atX (r : Row) (x : Space) := (∑ k, (r.coeff k:ℝ) * x k) + r.bias
def Row.sized (r : Row) (w : ℕ) := (∀ k, RatBits (r.coeff k) w) ∧ RatBits r.bias w

variable {J : Type} (R : J → Row)
def A : Matrix J (Fin 3) ℚ := fun i => (R i).coeff
def rhs := fun i => (R i).bias
def atlas : Atlas J where
  f i := ∑ k, ((R i).coeff k:ℝ) • ContinuousLinearMap.proj k
  b i := ((R i).bias:ℝ)
theorem value (x : Space) (i : J) : val (atlas R) x i = (R i).atX x := by
  simp [val,atlas,affineValue,Row.atX]
theorem via_vector (x : Space) (i : J) :
    affineValue (rationalSpatialForms (A R) i) (rhs R i) (vectorPoint x) =
      val (atlas R) x i := by
  rw [value]
  have c (j : Fin 3) : coordinate3 j (vectorPoint x) = x j := by fin_cases j <;> rfl
  simp [affineValue,rationalSpatialForms,c,A,rhs,Row.atX]
def tag := rationalLabelAt (A R) (rhs R)
theorem tag_eq (q : Sample) : tag R q = key (atlas R) (pt q) := by
  funext i
  rw [key,value]
  simp [tag,rationalLabelAt,rationalSign_cast,A,rhs,Row.atX,pt]
def pts (rows : List J) (fallback : J) :=
  listedArrangementPoints rows fallback (A R) (rhs R)
def sampleSet (rows : List J) (fallback : J) := pt '' (↑(pts R rows fallback) : Set Sample)

variable (rows : List J) (fallback : J)
theorem sample_count : (pts R rows fallback).card ≤ 4*(2*rows.length+1)^3 :=
  listedArrangementPoints_card _ _ _ _ (rationalSpatialForms (A R))
    (fun i k => congrFun (congrFun (rationalSpatialForms_matrix _) i) k)
theorem sample_correct (all : ∀ j, j ∈ rows) : Samples (atlas R) (sampleSet R rows fallback) := by
  constructor
  · intro x
    obtain ⟨q,h,e⟩ := listedArrangementPoints_cover rows fallback all (A R) (rhs R)
      (rationalSpatialForms (A R))
      (fun i k => congrFun (congrFun (rationalSpatialForms_matrix _) i) k) (vectorPoint x)
    refine ⟨pt q,⟨q,h,rfl⟩,?_⟩
    funext i
    have g := e i
    change affineSign (affineValue _ _ (vectorPoint (pt q))) = _ at g
    rw [via_vector,via_vector] at g
    exact g.symm
  rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ h
  exact congrArg pt (listedArrangementPoints_unique rows fallback (A R) (rhs R) a b ha hb
    (show tag R a = tag R b by rw [tag_eq,tag_eq,h]))

theorem sample_time {W : ℕ} (size : ∀ i, (R i).sized W) :
    (Lattice.arrange rows fallback (A R) (rhs R) W).work ≤
      Lattice.arrangementTime rows.length W ∧
    ∀ q ∈ pts R rows fallback, ∀ i, RatBits (q i) (616*W+248) :=
  Lattice.arrangement_cost rows fallback (A R) (rhs R) (rationalSpatialForms (A R))
    (fun i k => congrFun (congrFun (rationalSpatialForms_matrix _) i) k) le_rfl
    (fun i => (size i).1) (fun i => (size i).2)
end SmallCover.Draft.Stars.Fans
