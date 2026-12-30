import SmallCover.Draft.MinimumCode
import SmallCover.IntegerSignModel

/-! A regular closed solid with boundary carried by finitely many planes is constant on every sign cell of those planes. Open chambers suffice, including when a facet does not occupy its entire plane. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type} (f : J → E →L[ℝ] ℝ) (b : J → ℝ)

theorem misses_plane (j : J) (direction : ∃ v, f j v ≠ 0) {U : Set E}
    (op : IsOpen U) (ne : U.Nonempty) : (U ∩ {x | affineValue (f j) (b j) x ≠ 0}).Nonempty := by
  obtain ⟨x,hx⟩ := ne
  by_cases h : affineValue (f j) (b j) x = 0
  · obtain ⟨v,hv⟩ := direction
    have g : Continuous fun t : ℝ => x + t • v := by fun_prop
    obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp (op.preimage g) 0 (by simpa)
    have a : r/2 ∈ Metric.ball (0:ℝ) r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith
    refine ⟨_,small a,?_⟩
    change affineValue _ _ (x+(r/2) • v) ≠ 0
    unfold affineValue at *
    rw [map_add,map_smul,smul_eq_mul,add_right_comm,h,zero_add]
    exact mul_ne_zero (by positivity) hv
  exact ⟨x,hx,h⟩

theorem misses_all (direction : ∀ j, ∃ v, f j v ≠ 0) (L : Finset J) {U : Set E}
    (op : IsOpen U) (ne : U.Nonempty) :
    ∃ x ∈ U, ∀ j ∈ L, affineValue (f j) (b j) x ≠ 0 := by
  induction L using Finset.induction_on generalizing U with
  | empty => exact ⟨_,ne.choose_spec,by simp⟩
  | @insert j L _ ih =>
    have o : IsOpen {x | affineValue (f j) (b j) x ≠ 0} :=
      isOpen_ne_fun ((f j).continuous.add continuous_const) continuous_const
    obtain ⟨x,hx,g⟩ := ih (op.inter o) (misses_plane f b j (direction j) op ne)
    refine ⟨x,hx.1,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|h
    · exact hx.2
    exact g _ h

variable {P : Set E}
theorem chamber_inside (walls : ∀ x ∈ frontier P, ∃ j, affineValue (f j) (b j) x = 0)
    {σ : J → AffineSign} {x} (h : x ∈ affineCell f b σ) (hx : x ∈ interior P)
    (free : ∀ j, affineValue (f j) (b j) x ≠ 0) :
    affineCell f b σ ⊆ interior P := by
  have sub : affineCell f b σ ⊆ interior P ∪ (closure P)ᶜ := by
    intro y hy
    by_contra! n
    have bad : y ∈ frontier P := by
      rw [mem_union,mem_compl_iff] at n
      exact ⟨by tauto,by tauto⟩
    obtain ⟨j,g⟩ := walls y bad
    have a := h j
    have c := hy j
    have d := free j
    rw [g] at c
    cases e : σ j <;> rw [e] at c a <;> simp_all [AffineSign.holds]
  exact ((affineCell_preconnected f b σ).subset_or_subset isOpen_interior
    isClosed_closure.isOpen_compl (disjoint_left.mpr fun _ hp hc =>
      hc (subset_closure (interior_subset hp))) sub).resolve_right
      (fun g => g h (subset_closure (interior_subset hx)))

variable [Fintype J] [DecidableEq J]
theorem carrier_cells (reg : closure (interior P) = P) (direction : ∀ j, ∃ v, f j v ≠ 0)
    (walls : ∀ x ∈ frontier P, ∃ j, affineValue (f j) (b j) x = 0) :
    Cellwise (affineCell f b) P := by
  let L := Finset.univ.filter fun σ => affineCell f b σ ⊆ interior P
  let K := ⋃ σ ∈ L, closure (affineCell f b σ)
  have kc : IsClosed K := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have sub : interior P ⊆ K := by
    intro x hx
    by_contra hn
    obtain ⟨y,m,g⟩ := misses_all f b direction Finset.univ
      (isOpen_interior.inter kc.isOpen_compl) ⟨x,hx,hn⟩
    obtain ⟨σ,hy⟩ := affineCell_cover f b y
    have mem : σ ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _,chamber_inside f b walls
      hy m.1 (fun j => g j (Finset.mem_univ _))⟩
    exact m.2 (mem_iUnion₂.mpr ⟨σ,mem,subset_closure hy⟩)
  rintro σ ⟨x,hx,hp⟩
  obtain ⟨τ,m,t⟩ := mem_iUnion₂.mp (closure_minimal sub kc (reg.symm.subset hp))
  exact (affineCell_closure_cellwise f b τ σ ⟨x,hx,t⟩).trans
    ((closure_mono (Finset.mem_filter.mp m).2).trans reg.subset)

end SmallCover.Draft.Events
