import SmallCover.Draft.JointSurface
import Mathlib.Analysis.Convex.Combination

/-! Each tube is the convex hull of at most sixteen rational points, eight at either end. The two endpoints may be arbitrarily close. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric
open scoped Pointwise

def corners (r : ℝ) : Set Space := univ.pi (fun _ => {-r,r})
def extreme (x y : Space) (r : ℝ) (k : Bool × (Fin 3 → Bool)) : Space :=
  (if k.1 then x else y) + fun i => if k.2 i then -r else r
theorem extreme_range (x y : Space) (r : ℝ) :
    range (extreme x y r) = ({x,y} : Set Space) + corners r := by
  ext u
  constructor
  · rintro ⟨⟨b,f⟩,rfl⟩
    refine Set.mem_add.mpr ⟨if b then x else y,?_,(fun i => if f i then -r else r),?_,rfl⟩
    · cases b <;> simp
    intro i _
    cases e : f i <;> simp [e]
  intro hu
  obtain ⟨v,hv,w,hw,rfl⟩ := Set.mem_add.mp hu
  let f := fun i => decide (w i = -r)
  have h : (fun i => if f i then -r else r) = w := by
    ext i
    have h' : w i = -r ∨ w i = r := hw i (mem_univ i)
    by_cases hi : w i = -r
    · simp [f,hi]
    simp only [f,hi,decide_false,Bool.false_eq_true,if_false]
    exact (h'.resolve_left hi).symm
  rcases (show v = x ∨ v = y from hv) with rfl|rfl
  · exact ⟨(true,f),congrArg (v + ·) h⟩
  exact ⟨(false,f),congrArg (v + ·) h⟩

theorem corners_hull {r : ℝ} (hr : 0 ≤ r) :
    convexHull ℝ (corners r) = closedBall (0:Space) r := by
  unfold corners
  rw [convexHull_pi,closedBall_pi _ hr]
  simp [convexHull_pair,segment_eq_Icc (neg_le_self hr),Real.closedBall_eq_Icc]

theorem tube_hull (x y : Space) {r : ℝ} (hr : 0 ≤ r) :
    cthickening r (segment ℝ x y) = convexHull ℝ (range (extreme x y r)) := by
  rw [extreme_range,convexHull_add,convexHull_pair,corners_hull hr,
    (isCompact_segment _ _).add_closedBall_zero hr]

def RatPoint (x : Space) : Prop := ∀ i, ∃ a : ℚ, x i = (a:ℝ)
theorem extreme_rational {x y : Space} (hx : RatPoint x) (hy : RatPoint y) (r : ℚ) (k) :
    RatPoint (extreme x y r k) := by
  intro i
  obtain ⟨a,ha⟩ := hx i
  obtain ⟨b,hb⟩ := hy i
  refine ⟨(if k.1 then a else b) + (if k.2 i then -r else r),?_⟩
  simp only [extreme,Pi.add_apply]
  split_ifs <;> simp [ha,hb]

theorem position_rational {E V : Type} [Numbering (Node E V)] [Fintype E] (H : E → Class → V)
    (A : Finset Class) (ε : ℝ) (v : Node E V) : RatPoint (position H A ε v) := by
  intro i
  refine ⟨(lattice H A ε v i:ℚ) / denominator H A ε,?_⟩
  simp [position,liftPoint]

end SmallCover.Draft.Stars
