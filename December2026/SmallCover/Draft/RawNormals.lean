import SmallCover.Draft.RawProduct
import SmallCover.Draft.RawRoutine

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {p : Blade} {u : Bool} {x : Space} {R : List Facet}
theorem height_zero : height p u x = 0 ↔ x ∈ plane p := by
  cases u <;> simp [height,plane,sub_eq_zero,eq_comm]
theorem nonneg (h : x ∈ closure (half p u)) : 0 ≤ height p u x := by
  rcases plane_test.mp h with t|t
  · exact ((height_iff _ _ _).mpr t).le
  exact (height_zero.mpr t).ge
theorem strict (a : panel f ⊆ closure (half p u)) (n : ¬panel f ⊆ plane p) :
    heart f ⊆ half p u := by
  rintro _ ⟨i,j,k,hi,hj,hk,t,rfl⟩
  have h := (subset_convexHull ℝ (corners f)).trans a
  have f₁ := nonneg (h (show f.1 ∈ corners f by simp [corners]))
  have f₂ := nonneg (h (show f.2.1 ∈ corners f by simp [corners]))
  have f₃ := nonneg (h (show f.2.2 ∈ corners f by simp [corners]))
  rw [← height_iff]
  have v : height p u (i • f.1 + j • f.2.1 + k • f.2.2) =
      i * height p u f.1 + j * height p u f.2.1 + k * height p u f.2.2 := by
    cases u <;> simp [height]
    · linear_combination -(p.2:ℝ)*t
    linear_combination (p.2:ℝ)*t
  rw [v]
  rcases f₁.eq_or_lt with e|e
  · rcases f₂.eq_or_lt with w|w
    · rcases f₃.eq_or_lt with b|b
      · exact (n (level_iff.mp ⟨height_zero.mp e.symm,height_zero.mp w.symm,
          height_zero.mp b.symm⟩)).elim
      positivity
    positivity
  positivity

theorem normal_of_solid (J : Separation) (D : Divergence) (S : Sheet M L)
    (a : transverse M p) (V : Sheet (M ∩ half p u) R) : Trimmed M p u R := by
  refine ⟨V.localChart,(boundary S.op a u).symm.trans V.cover,V.proper,V.shared,?_⟩
  intro f l
  by_cases z : panel f ⊆ plane p
  · have old := correct J D S
    have new := correct J D V
    have k : f ∈ faceList (build J V D) := (regroup V).mem_iff.mpr l
    have e : (build J V D).material = (build J S D).material ∩ half p u := rfl
    exact Or.inr ⟨cap_open old a new e k z,direction_of_shape new e k z⟩
  have sub : panel f ⊆ closure (half p u) := by
    intro y m
    have w : y ∈ frontier (M ∩ half p u) :=
      V.cover.symm.subset (mem_iUnion₂.mpr ⟨f,l,m⟩)
    exact closure_mono inter_subset_right w.1
  have b := strict sub z
  refine Or.inl ⟨b,?_⟩
  intro i j k hi hj hk t
  have q := b (show i • f.1 + j • f.2.1 + k • f.2.2 ∈ heart f from ⟨i,j,k,hi,hj,hk,t,rfl⟩)
  filter_upwards [(open_half p u).mem_nhds q,V.outward f l i j k hi hj hk t] with y h w
  simpa only [mem_inter_iff,h,and_true] using w

def oblique (v : Space) (p : Blade) (y : Space) := y + ((p.2:ℝ) - y p.1) • v
theorem cap_closure (S : Sheet M L) (a : transverse M p) :
    closure (M ∩ plane p) = closure M ∩ plane p := by
  have cl : IsClosed (plane p) := isClosed_eq (continuous_apply _) continuous_const
  refine Subset.antisymm (subset_inter (closure_mono inter_subset_left)
    (closure_minimal inter_subset_right cl)) ?_
  rintro x ⟨h,t⟩
  obtain ⟨r,v,hr,k,z⟩ := product S a t
  have fx : oblique v p x = x := by
    have e : x p.1 = p.2 := t
    simp [oblique,e]
  have co : Continuous (oblique v p) := by unfold oblique;fun_prop
  apply mem_closure_iff.mpr
  intro W ow w
  obtain ⟨y,⟨m,b,c⟩,d⟩ := mem_closure_iff.mp h _
    (Metric.isOpen_ball.inter ((ow.inter Metric.isOpen_ball).preimage co))
    ⟨Metric.mem_ball_self hr,by rw [mem_preimage,fx];exact ⟨w,Metric.mem_ball_self hr⟩⟩
  refine ⟨oblique v p y,b,(z _ m _ c).1.mp d,?_⟩
  simp [plane,oblique,k]

end SmallCover.Draft.Clip.Position.Raw
