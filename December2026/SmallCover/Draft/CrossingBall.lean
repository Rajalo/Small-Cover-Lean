import SmallCover.Draft.RayCount

/-! A regular closed set whose frontier is locally carried by one plane changes side at every transverse crossing. Both open half-balls are tested, including the case of a cavity. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Set E} {x : E}
  {f : E →L[ℝ] ℝ} {r : ℝ}

theorem perturb {U : Set E} (op : IsOpen U) (ne : U.Nonempty)
    (p : E) (hp : f p ≠ f x) : ∃ z ∈ U, f z ≠ f x := by
  obtain ⟨y,hy⟩ := ne
  by_cases g : f y = f x
  · have c : Continuous fun a : ℝ => y + a • (p-x) := by fun_prop
    obtain ⟨a,h,b⟩ := Metric.isOpen_iff.mp (op.preimage c) 0 (by simpa)
    have m : a/2 ∈ Metric.ball (0:ℝ) a := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith
    refine ⟨_,b m,?_⟩
    change f (y + (a/2) • (p-x)) ≠ _
    rw [map_add,map_smul,map_sub,smul_eq_mul,g]
    exact fun e => (mul_ne_zero (show a/2 ≠ 0 by positivity) (sub_ne_zero.mpr hp)) (by linarith)
  exact ⟨y,hy,g⟩

theorem flip_at (reg : closure (interior P) = P) (hit : x ∈ frontier P)
    (h : 0 < r) (wall : ∀ z ∈ Metric.ball x r, z ∈ frontier P → f z = f x)
    {u v : E} (hu : u ∈ Metric.ball x r) (hv : v ∈ Metric.ball x r)
    (l : f u < f x) (g : f x < f v) : u ∈ interior P ↔ v ∉ interior P := by
  let B := Metric.ball x r
  have cl : IsClosed P := reg ▸ isClosed_closure
  have c : x ∈ closure (interior P) := reg.symm ▸ (frontier_subset_iff_isClosed.mpr cl hit)
  have d : x ∈ closure Pᶜ := by rw [closure_compl]; exact hit.2
  have e := mem_closure_iff.mp c B Metric.isOpen_ball (Metric.mem_ball_self h)
  have k := mem_closure_iff.mp d B Metric.isOpen_ball (Metric.mem_ball_self h)
  obtain ⟨p,⟨pB,pI⟩,np⟩ := perturb (Metric.isOpen_ball.inter isOpen_interior) e u l.ne
  obtain ⟨z,⟨zB,zO⟩,nz⟩ := perturb (Metric.isOpen_ball.inter cl.isOpen_compl) k u l.ne
  have li : IsLinearMap ℝ f := ⟨map_add f, fun a y => map_smul f a y⟩
  have a (w) (wb : w ∈ B) (hl : f w < f x) : w ∈ interior P ↔ u ∈ interior P :=
    same_side ((convex_ball x r).inter (convex_halfSpace_lt li (f x))).isPreconnected
      (fun y hy m => ne_of_lt hy.2 (wall y hy.1 m)) ⟨wb,hl⟩ ⟨hu,l⟩
  have b (w) (wb : w ∈ B) (hl : f x < f w) : w ∈ interior P ↔ v ∈ interior P :=
    same_side ((convex_ball x r).inter (convex_halfSpace_gt li (f x))).isPreconnected
      (fun y hy m => ne_of_gt hy.2 (wall y hy.1 m)) ⟨wb,hl⟩ ⟨hv,g⟩
  constructor
  · intro m n
    rcases lt_or_gt_of_ne nz with t|t
    · exact zO (interior_subset ((a z zB t).mpr m))
    exact zO (interior_subset ((b z zB t).mpr n))
  intro n
  rcases lt_or_gt_of_ne np with t|t
  · exact (a p pB t).mp pI
  exact (n ((b p pB t).mp pI)).elim

end SmallCover.Draft.Ray
