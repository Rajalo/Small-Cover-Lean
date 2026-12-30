import SmallCover.Draft.TriangleCarriers
import SmallCover.Draft.TubePath

/-! Frontier extraction in a conforming subdivision. The only local topological property needed of its tetrahedra is strong connectivity in each interior star. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Grid Events
variable {I : Type}
def faceSet (p : Triple) : Set Space :=
  {x | facePoint p (vectorPoint x)}
structure Complex3 (I : Type) where
  tets : ℕ
  walls : ℕ
  region : Fin tets → Set Space
  window : Set Space
  label : I → Fin tets → Bool
  left : Fin walls → Fin tets
  right : Fin walls → Fin tets
  tri : Fin walls → Triple

namespace Complex3
variable (T : Complex3 I)
def stepAt (x : Space) (a b : Fin T.tets) :=
  ∃ f, x ∈ faceSet (T.tri f) ∧
    ((T.left f = a ∧ T.right f = b) ∨ (T.left f = b ∧ T.right f = a))

/-- A conforming triangulation has disjoint open triangles and distinct
triangles meet only in common faces. This condition is hereditary. -/
def commonFaces (p q : Triple) :=
  faceSet p ∩ faceSet q =
    convexHull ℝ ((range fun i j => (p i j:ℝ)) ∩ (range fun i j => (q i j:ℝ)))

structure Valid (F : I → Set Space) : Prop where
  large : ∀ i, F i ⊆ T.window
  opened : IsOpen T.window
  dense : T.window ⊆ closure (⋃ j, T.region j)
  uniform : ∀ i j, ∀ x ∈ T.region j, T.label i j = true ↔ x ∈ F i
  proper : ∀ f, ∃ j, faceNormal (tripleFrame (T.tri f)) j ≠ 0
  compatible : ∀ f g, f ≠ g → commonFaces (T.tri f) (T.tri g) ∧
    faceSet (T.tri f) ≠ faceSet (T.tri g)
  faces : ∀ f, faceSet (T.tri f) ⊆ closure (T.region (T.left f)) ∩ closure (T.region (T.right f))
  star : ∀ x ∈ T.window, ∀ a b, x ∈ closure (T.region a) → x ∈ closure (T.region b) →
    Relation.ReflTransGen (T.stepAt x) a b

variable {T} {F : I → Set Space}
theorem chamber_near (h : T.Valid F) {U : Set Space} (op : IsOpen U)
    {x : Space} (hx : x ∈ T.window) (hU : x ∈ closure U) :
    ∃ j, x ∈ closure (U ∩ T.region j) := by
  have aux : U ∩ T.window ⊆ closure (⋃ j, U ∩ T.region j) := by
    intro y hy
    apply mem_closure_iff.mpr
    intro V v yv
    obtain ⟨z,⟨zv,zu⟩,g⟩ := mem_closure_iff.mp (h.dense hy.2) (V ∩ U)
      (v.inter op) ⟨yv,hy.1⟩
    obtain ⟨j,e⟩ := mem_iUnion.mp g
    exact ⟨z,zv,mem_iUnion.mpr ⟨j,zu,e⟩⟩
  have a : x ∈ closure (U ∩ T.window) := by
    apply mem_closure_iff.mpr
    intro V v xv
    obtain ⟨y,⟨yv,yw⟩,yu⟩ := mem_closure_iff.mp hU _ (v.inter h.opened) ⟨xv,hx⟩
    exact ⟨y,yv,yu,yw⟩
  have g := closure_minimal aux isClosed_closure a
  rw [closure_iUnion_of_finite] at g
  exact mem_iUnion.mp g

def paint (T : Complex3 I) (ids : List I) (j : Fin T.tets) :=
  ids.any (fun i => T.label i j)
def seam (T : Complex3 I) (ids : List I) (f : Fin T.walls) :=
  T.paint ids (T.left f) != T.paint ids (T.right f)
def extract (T : Complex3 I) (ids : List I) :=
  (List.finRange T.walls).filter (T.seam ids)

variable {ids : List I}
theorem paint_iff (h : T.Valid F) (all : ∀ i, i ∈ ids) (j) {x} (g : x ∈ T.region j) :
    T.paint ids j = true ↔ x ∈ ⋃ i, F i := by
  simp only [paint,List.any_eq_true,all,true_and,mem_iUnion]
  exact exists_congr (fun i => h.uniform i j x g)

theorem seam_between {x : Space} {a b : Fin T.tets} (path : Relation.ReflTransGen (T.stepAt x) a b)
    (ne : T.paint ids a ≠ T.paint ids b) :
    ∃ f ∈ T.extract ids, x ∈ faceSet (T.tri f) := by
  induction path with
  | refl => exact (ne rfl).elim
  | @tail b c _ edge ih =>
    by_cases e : T.paint ids a = T.paint ids b
    · obtain ⟨f,g,k⟩ := edge
      refine ⟨f,List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩,g⟩
      have d : T.paint ids b ≠ T.paint ids c := fun v => ne (e.trans v)
      rcases k with ⟨u,w⟩|⟨u,w⟩ <;> simp [seam,u,w,d,d.symm]
    exact ih e

end Complex3

end SmallCover.Draft.Stars
