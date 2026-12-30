import SmallCover.Draft.SlitScale

/-! Lemmas 28 and 29, in physical coordinates. D encodes the
original cycles and the selected unit segments in an integral mesh.
The first hit is forced by the input bars. The denominator w converts
one mesh unit to 1/w in the plane. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {c : ℝ} {p : Plane} {P : Set Plane}

theorem straight_dilation (hc : 0 < c) :
    straight (dilation hc '' P) (dilation hc p) ↔ straight P p := by
  let f := dilation hc
  constructor
  · rintro ⟨i,h|h⟩
    · refine ⟨i,.inl ?_⟩
      filter_upwards [(f.continuous.tendsto p).eventually h] with q g
      exact (f.injective.mem_set_image (s:=P) (a:=q)).symm.trans
        (g.trans (axis_scale hc i p.1 q.1))
    · refine ⟨i,.inr ?_⟩
      filter_upwards [(f.continuous.tendsto p).eventually h] with q g
      exact (f.injective.mem_set_image (s:=P) (a:=q)).symm.trans
        (g.trans (axis_scale hc i p.2 q.2))
  have t : Tendsto f.symm (𝓝 (f p)) (𝓝 p) := by simpa using f.symm.continuous.tendsto (f p)
  rintro ⟨i,h|h⟩
  · refine ⟨i,.inl ?_⟩
    filter_upwards [t.eventually h] with q g
    obtain ⟨z,rfl⟩ := f.surjective q
    rw [f.symm_apply_apply] at g
    exact (f.injective.mem_set_image (s:=P) (a:=z)).trans
      (g.trans (axis_scale hc i p.1 z.1).symm)
  · refine ⟨i,.inr ?_⟩
    filter_upwards [t.eventually h] with q g
    obtain ⟨z,rfl⟩ := f.surjective q
    rw [f.symm_apply_apply] at g
    exact (f.injective.mem_set_image (s:=P) (a:=z)).trans
      (g.trans (axis_scale hc i p.2 z.2).symm)

theorem scale_turns (hc : 0 < c) : turns (stretch c P) = dilation hc '' turns P := by
  let f := dilation hc
  ext q
  obtain ⟨z,rfl⟩ := f.surjective q
  change f z ∈ turns (f '' P) ↔ f z ∈ f '' turns P
  rw [f.injective.mem_set_image]
  simp only [turns,mem_setOf_eq,← f.image_frontier,f.injective.mem_set_image,
    show straight (f '' P) (f z) ↔ straight P z from straight_dilation hc]

namespace Cycles
variable {n : ℕ} (D : Cycles n) {w : ℤ}

theorem new_corners (hw : 0 < w) :
    let A := turns (unitImage w D.Q) \ turns (unitImage w D.P)
    A.Finite ∧ A.ncard ≤ 4*n := by
  have pos : (0:ℝ) < (w:ℝ)⁻¹ := by positivity
  dsimp only [unitImage]
  rw [scale_turns pos,scale_turns pos,← image_diff (dilation pos).injective]
  exact ⟨D.four_per_hole.1.image _,(ncard_image_le D.four_per_hole.1).trans D.four_per_hole.2⟩

theorem same_lines (hw : 0 < w) (j : ℤ) (s y : ℝ)
    (low : 1/(w:ℝ)/2 < s) (high : s < 1/(w:ℝ)) :
    ((j:ℝ)/w+s,y) ∈ unitImage w D.Q ↔ ((j:ℝ)/w+s,y) ∈ unitImage w D.P := by
  have pos : (0:ℝ) < w := by positivity
  have lt : 1/2 < (w:ℝ)*s := by
    have := (div_lt_iff₀ pos).mp (show 1/(w:ℝ) < 2*s by linarith)
    nlinarith
  have gt : (w:ℝ)*s < 1 := by rw [mul_comm]; exact (lt_div_iff₀ pos).mp high
  rw [to_mesh hw,to_mesh hw]
  simp only [mul_add,mul_div_cancel₀ _ pos.ne']
  exact surviving_lines D.orig_parts.regular D.a D.b D.t j _ _ lt gt

theorem opening (hw : 0 < w) :
    let A := unitImage w D.P
    let B := unitImage w D.Q
    simple B ∧ B ⊆ A ∧ AtScale (factor n*w) B ∧
    (turns B \ turns A).Finite ∧ (turns B \ turns A).ncard ≤ 4*n ∧
    ∀ (j : ℤ) (s y : ℝ), 1/(w:ℝ)/2 < s → s < 1/(w:ℝ) →
      (((j:ℝ)/w+s,y) ∈ B ↔ ((j:ℝ)/w+s,y) ∈ A) :=
  ⟨(D.physical hw).2,image_mono D.shrink,(D.physical hw).1,
    (D.new_corners hw).1,(D.new_corners hw).2,D.same_lines hw⟩

theorem exact_budget (hw : 0 < w) (K : ℕ) :
    let A := unitImage w D.P
    let B := unitImage w D.Q
    (HasBoxes 1 B K ↔ HasBoxes 1 A K) ∧ (discoCover 1 B K ↔ discoCover 1 A K) ∧
      (discoPartition 1 B K ↔ discoPartition 1 A K) := by
  have c : HasBoxes 1 (unitImage w D.Q) K ↔ HasBoxes 1 (unitImage w D.P) K := by
    rw [normalized_boxes hw,normalized_boxes hw]
    exact restore D.preserves w K
  have pos : (0:ℝ) < (w:ℝ)⁻¹ := by positivity
  have a := disco_equivalence zero_lt_one (D.orig_parts.stretching pos) K
  have b := disco_equivalence zero_lt_one (D.new_parts.stretching pos) K
  exact ⟨c,b.2.trans (c.trans a.2.symm),b.1.trans (c.trans a.1.symm)⟩

end Cycles

end SmallCover.Draft.Mesh.Surgery

