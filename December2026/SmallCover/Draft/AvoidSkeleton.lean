import SmallCover.Draft.CommonRefinement
import SmallCover.Draft.TriangleCrossing

/-! A finite family of line segments cannot separate an open ball in three dimensions. Choose an intermediate point outside every plane through an endpoint and one of the segments. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Complex3
set_option maxHeartbeats 2200000

open Set Grid Events Relation
abbrev Rod := Space × Space
def wire (e : Rod) := segment ℝ e.1 e.2
def free {J : Type} (e : J → Rod) (x : Space) := ∀ j, x ∉ wire (e j)

theorem planeThrough (x : Space) (e : Rod) :
    ∃ f : Space →L[ℝ] ℝ, (∃ v, f v ≠ 0) ∧ ∀ y ∈ wire e, f y = f x := by
  let V : Bool → Space := fun r => if r then e.1-x else e.2-x
  let S := Submodule.span ℝ (range V)
  have sub : S < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro h
    have bad := finrank_le_of_span_eq_top (R:=ℝ) (v:=V) h
    simp [Space,Pt,Module.finrank_pi] at bad
  obtain ⟨g,hg,kg⟩ := S.exists_le_ker_of_lt_top sub
  have a (r) : g (V r) = 0 := kg (Submodule.subset_span (mem_range_self r))
  have p : g e.1 = g x := sub_eq_zero.mp (by simpa [V] using a true)
  have q : g e.2 = g x := sub_eq_zero.mp (by simpa [V] using a false)
  refine ⟨g.toContinuousLinearMap,?_,?_⟩
  · by_contra! h
    exact hg (LinearMap.ext fun y => h y)
  rintro _ ⟨r,s,_,_,a,rfl⟩
  change g _ = g _
  rw [map_add,map_smul,map_smul,q,p,← add_smul,a,one_smul]

variable {J : Type} [Fintype J] {e : J → Rod} {U : Set Space}
theorem find_free (e : J → Rod) (op : IsOpen U) (ne : U.Nonempty) :
    ∃ x ∈ U, free e x := by
  choose f a m using fun j => planeThrough 0 (e j)
  obtain ⟨x,hx,b⟩ := misses_all f 0 a Finset.univ op ne
  exact ⟨x,hx,fun j hj => b j (Finset.mem_univ _)
    (by simp [affineValue,m j x hj])⟩

omit [Fintype J] in
theorem unblocked {x w : Space} (a : free e x) (f : J → Space →L[ℝ] ℝ)
    (m : ∀ j, ∀ y ∈ wire (e j), f j y = f j x) (b : ∀ j, f j w ≠ f j x) :
    ∀ y ∈ segment ℝ x w, free e y := by
  rintro _ ⟨s,t,_,_,eq,rfl⟩ j g
  by_cases z : t = 0
  · subst t
    rw [add_zero] at eq
    rw [eq,one_smul,zero_smul,add_zero] at g
    exact a j g
  have h := m j _ g
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at h
  apply b j
  apply mul_left_cancel₀ z
  linear_combination h - (f j x)*eq

theorem detour (op : IsOpen U) (cv : Convex ℝ U) {x y : Space}
    (hx : x ∈ U) (hy : y ∈ U) (ax : free e x) (ay : free e y) :
    ∃ S : Set Space, IsPreconnected S ∧ x ∈ S ∧ y ∈ S ∧ S ⊆ U ∧ ∀ z ∈ S, free e z := by
  let v : Bool → Space := fun t => if t then x else y
  choose f g m using fun k : Bool × J => planeThrough (v k.1) (e k.2)
  obtain ⟨w,u,h⟩ := misses_all f (fun k => -f k (v k.1)) g Finset.univ op ⟨x,hx⟩
  have usable (t) (ht : free e (v t)) : ∀ z ∈ segment ℝ (v t) w, free e z := by
    apply unblocked ht (fun j => f (t,j)) (fun j => m (t,j))
    intro j eq
    apply h (t,j) (Finset.mem_univ _)
    simp [affineValue,eq]
  refine ⟨segment ℝ x w ∪ segment ℝ y w,IsPreconnected.union w
    (right_mem_segment _ _ _) (right_mem_segment _ _ _)
    (convex_segment _ _).isPreconnected (convex_segment _ _).isPreconnected,
    Or.inl (left_mem_segment _ _ _),Or.inr (left_mem_segment _ _ _),
    union_subset (cv.segment_subset hx u) (cv.segment_subset hy u),?_⟩
  exact fun z hz => hz.elim (usable true ax z) (usable false ay z)

end SmallCover.Draft.Stars.Complex3
