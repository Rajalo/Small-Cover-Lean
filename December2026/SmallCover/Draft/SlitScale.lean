import SmallCover.Draft.MeshRational

/-! The denominators before and after taking physical units.
Zero holes leave the region unchanged. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Cycles
variable {n : ℕ} (D : Cycles n) (i : Fin n) {p : Plane}

def factor (n : ℕ) : ℤ := 16*((n:ℤ)+1)
theorem factor_pos (n : ℕ) : 0 < factor n := by unfold factor; omega

theorem left_mark : Mark (factor n) (D.l i) := by
  refine ⟨factor n * D.a i + 4*((i.val:ℤ)+1)-1,?_⟩
  unfold l lo factor
  push_cast
  have ne : 16*((n:ℝ)+1) ≠ 0 := by positivity
  rw [mul_add,mul_div_cancel₀ _ ne]
  ring

theorem right_mark : Mark (factor n) (D.r i) := by
  refine ⟨factor n * D.a i + 4*((i.val:ℤ)+1)+1,?_⟩
  unfold r hi factor
  push_cast
  have ne : 16*((n:ℝ)+1) ≠ 0 := by positivity
  rw [mul_add,mul_div_cancel₀ _ ne]
  ring

theorem mesh_output : AtScale (factor n) D.Q := by
  have hd := factor_pos n
  rw [D.pieces]
  apply AtScale.merge
  · apply mesh_union full D.subd.fin.diff
    intro z hz
    exact at_plate hd (by linarith : (z.col:ℝ) < z.col+(1:ℝ))
      (Int.cast_lt.mpr (D.subd.pos z hz.1)) (whole_mark ..) (next_mark ..)
      (whole_mark ..) (whole_mark ..)
  have claim := mesh_union (d:=factor n) D.halves (finite_univ : (univ : Set (Fin n)).Finite)
  rw [biUnion_univ] at claim
  apply claim
  intro j _
  exact (at_plate hd (D.width j).1 (D.height j) (whole_mark ..) (D.left_mark j)
    (whole_mark ..) (whole_mark ..)).merge
    (at_plate hd (D.width j).2.2 (D.height j) (D.right_mark j) (next_mark ..)
    (whole_mark ..) (whole_mark ..))

theorem simple_mesh : simple D.Q :=
  ⟨AtScale.poly (factor_pos n) D.mesh_output D.regular D.cut_orthogonal,D.one_boundary⟩

theorem physical {w : ℤ} (hw : 0 < w) :
    AtScale (factor n*w) (unitImage w D.Q) ∧ simple (unitImage w D.Q) := by
  have a := D.mesh_output.normal (factor_pos n) hw
  have pos : (0:ℝ) < (w:ℝ)⁻¹ := by positivity
  exact ⟨a,AtScale.poly (mul_pos (factor_pos n) hw) a (regular_scale pos D.regular)
    (orthogonal_scale pos D.cut_orthogonal),scale_rim hw D.one_boundary⟩

theorem columnar : Columnar D.P := by
  intro z hz
  obtain ⟨u,hu,h⟩ := mem_iUnion₂.mp hz
  refine ⟨u.col,h.1.1,h.1.2,?_⟩
  intro s hs hs'
  exact mem_iUnion₂.mpr ⟨u,hu,⟨by dsimp; linarith,by dsimp; linarith⟩,h.2⟩

theorem preserves : PreservesColumns D.P D.Q :=
  cut_preserves D.orig_parts.regular D.columnar (slit_facts D.a D.b D.t).1
    (slit_facts D.a D.b D.t).2

theorem empty_family (D : Cycles 0) : D.Q = D.P := by
  ext p
  exact (D.away (by simp)).atPoint

end Cycles

end SmallCover.Draft.Mesh.Surgery
