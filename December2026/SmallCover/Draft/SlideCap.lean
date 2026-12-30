import SmallCover.Draft.GridApplication
import SmallCover.Draft.RayCount

/-! For a transverse cut there is a direction within every local carrier plane that moves across the cutting plane. Small parallel translations in this direction preserve material away from the carriers. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Filter Topology
variable {L : Set Space} {x : Space} {p : Blade} {u : Bool}
def functional (n : Space) : Space →L[ℝ] ℝ :=
  ∑ j, (n j) • ContinuousLinearMap.proj j
theorem value (n z : Space) : functional n z = eval n z := by
  simp [functional,eval,ContinuousLinearMap.sum_apply]
theorem eval_one (n : Space) (i : Fin 3) : eval n (unitNormal i) = n i := by
  simp [eval,unitNormal,mul_ite]

theorem slides (j : Fin 3) (bad : unitNormal j ∉ Submodule.span ℝ L) :
    ∃ v : Space, v j = 1 ∧ ∀ n ∈ L, functional n v = 0 := by
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at bad
  push_neg at bad
  obtain ⟨φ,h,g⟩ := bad
  let w := fun i => φ (unitNormal i)
  refine ⟨(w j)⁻¹ • w,inv_mul_cancel₀ g,?_⟩
  intro n hn
  have o : ∑ i, n i • unitNormal i = n := by
    funext i; simp [Finset.sum_apply,unitNormal,mul_ite]
  have e : φ n = 0 := (Submodule.mem_dualAnnihilator _).mp h n (Submodule.subset_span hn)
  have a : functional n w = 0 := by
    rw [value,eval]
    calc
      _ = φ (∑ i, n i • unitNormal i) := by simp [map_sum,w]
      _ = 0 := by rw [o,e]
  rw [map_smul,a,smul_zero]

theorem slide_point (h : x ∈ plane p) (u : Bool)
    (bad : unitNormal p.1 ∉ Submodule.span ℝ L) {r : ℝ} (hr : 0 < r) :
    ∃ v : Space, x+v ∈ Metric.ball x r ∩ half p u ∧ ∀ n ∈ L, functional n v = 0 := by
  obtain ⟨v,hv,g⟩ := slides p.1 bad
  have c : Continuous fun t : ℝ => x + t • v := by fun_prop
  obtain ⟨a,ha,m⟩ := Metric.isOpen_iff.mp ((show IsOpen (Metric.ball x r) from Metric.isOpen_ball).preimage c) 0
    (by simpa using Metric.mem_ball_self (x:=x) hr)
  let t := if u then a/2 else -(a/2)
  have ht : t ∈ Metric.ball (0:ℝ) a := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]; unfold t; split <;> constructor <;> linarith
  refine ⟨t • v,⟨m ht,?_⟩,fun n hn => by rw [map_smul,g n hn,smul_zero]⟩
  have hx : x p.1 = (p.2:ℝ) := h
  cases u <;> simp [half,t,hx,hv] <;> linarith

theorem dense_clear (L : Set Space) (l : L.Finite) (live : ∀ n ∈ L, n ≠ 0)
    (x : Space) {U : Set Space} (o : IsOpen U) (a : U.Nonempty) :
    ∃ z ∈ U, ∀ n ∈ L, functional n z ≠ functional n x := by
  have g (n) (m : n ∈ L) : ∃ v, functional n v ≠ 0 := by
    by_contra! e
    exact live n m (funext fun j => (eval_one n j).symm.trans ((value _ _).symm.trans (e _)))
  letI := l.fintype
  obtain ⟨z,t,k⟩ := misses_all (fun i : L => functional i.val)
    (fun i => -functional i.val x) (fun i => g _ i.property) Finset.univ o a
  exact ⟨z,t,fun n m e => k ⟨n,m⟩ (Finset.mem_univ _) (by simp [affineValue,e])⟩

end SmallCover.Draft.Clip.Position
