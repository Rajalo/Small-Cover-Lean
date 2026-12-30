import SmallCover.Draft.Decision

/-! A uniform bound on the geometric diameter of both families. The
bound holds also when the input graph has no clique of the requested size.
The metric on a pair of reals is the maximum of the coordinate distances. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {m k n : ℕ} {G : ℤ → ℤ → Prop}

theorem physical_box (hm : 4 ≤ m) (hk : 0 < k) :
    output G m k ⊆ box (squareHull (2*span k+22)) := by
  rintro p ⟨w,hw,rfl⟩
  have g := (network_net G hm hk).body.2.1
  rw [domain,scaled_rectangles (budget_pos hk) g] at hw
  obtain ⟨_,⟨e,he,rfl⟩,hw⟩ := mem_iUnion₂.mp hw
  have h := drawing_bounds hm hk he
  have a : 0 ≤ 8*((blocks k).card:ℤ) := by positivity
  have ht : withinBox (thick (blocks k).card e) (squareHull (width m k * (2*span k+22))) := by
    simp only [withinBox,squareHull] at h
    have l := mul_le_mul_of_nonneg_left h.1 a
    have r := mul_le_mul_of_nonneg_left h.2.1 a
    have b := mul_le_mul_of_nonneg_left h.2.2.1 a
    have t := mul_le_mul_of_nonneg_left h.2.2.2 a
    rw [mul_neg] at l b
    have eq : width m k * (2*span k+22) =
        8*((blocks k).card:ℤ)*radiusBound m k + 2*(2*span k+22) := by
      unfold width side radiusBound
      ring
    have sp : 0 ≤ span k := by unfold span; omega
    simp only [withinBox,thick,squareHull,eq]
    omega
  have b := within_subset ht hw
  have pos : (0:ℝ) < width m k := Int.cast_pos.mpr (width_pos hm k)
  simp only [box,squareHull,mem_prod,mem_Icc,Int.cast_neg,Int.cast_mul] at b ⊢
  simp only [le_inv_mul_iff₀ pos,inv_mul_le_iff₀ pos,mul_neg]
  exact b

theorem cut_smaller (hm : 4 ≤ m) (hk : 0 < k) (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    cutOutput G m k a b t ⊆ output G m k := by
  apply image_mono
  have h := (network_net G hm hk).body
  have reg : closure (interior (domain G m k)) = domain G m k :=
    (thick_properties (budget_pos hk) h.1 h.2.1).1
  exact (closure_mono inter_subset_left).trans reg.subset

theorem geometric_diameter (hm : 4 ≤ m) (hk : 0 < k)
    {p q : Plane} (hp : p ∈ output G m k) (hq : q ∈ output G m k) :
    dist p q ≤ 160*(k:ℝ)+44 := by
  have x := physical_box hm hk hp
  have y := physical_box hm hk hq
  simp only [box,squareHull,span,mem_prod,mem_Icc] at x y
  push_cast at x y
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  exact max_le (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩)

theorem cut_diameter (hm : 4 ≤ m) (hk : 0 < k)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) {p q : Plane}
    (hp : p ∈ cutOutput G m k a b t) (hq : q ∈ cutOutput G m k a b t) :
    dist p q ≤ 160*(k:ℝ)+44 :=
  geometric_diameter hm hk (cut_smaller hm hk a b t hp) (cut_smaller hm hk a b t hq)

theorem compiler_diameter (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    {p q : Plane} (hp : p ∈ (reduceGraph input k).region) (hq : q ∈ (reduceGraph input k).region) :
    dist p q ≤ 160*(k:ℝ)+44 := by
  rw [reduceGraph,compiler_region _ hk] at hp hq
  exact geometric_diameter (le_max_right ..) (by omega) hp hq

end SmallCover.Draft.Mesh
