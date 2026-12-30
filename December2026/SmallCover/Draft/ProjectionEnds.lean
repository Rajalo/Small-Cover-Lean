import SmallCover.Draft.ShellAtoms
import Mathlib.Topology.Order.IntermediateValue

/-! Extrema are attained on the boundary. This gives a test for the escaping side of a face and the index intervals used in the three-level stream. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Stars
variable {M : Set Space}

theorem frontier_ends (op : IsOpen M) (co : IsCompact (closure M)) (ne : M.Nonempty)
    (j : Fin 3) :
    ∃ x ∈ frontier M, ∃ y ∈ frontier M, (∀ z ∈ M, x j < z j ∧ z j < y j) ∧
      (∀ z ∈ closure M, x j ≤ z j ∧ z j ≤ y j) := by
  have c : Continuous (fun z : Space => z j) := continuous_apply j
  obtain ⟨x,hx,l⟩ := co.exists_isMinOn ne.closure c.continuousOn
  obtain ⟨y,hy,h⟩ := co.exists_isMaxOn ne.closure c.continuousOn
  have bd (z) (g : z ∈ closure M) : x j ≤ z j ∧ z j ≤ y j := ⟨l g,h g⟩
  have z : (fun z : Space => z j) '' M ⊆ Icc (x j) (y j) := by
    rintro _ ⟨a,b,rfl⟩
    exact bd a (subset_closure b)
  have inner := interior_mono z
  have ov : IsOpen ((fun z : Space => z j) '' M) := isOpenMap_eval j M op
  rw [ov.interior_eq,interior_Icc] at inner
  have e (a) (b : a ∈ M) : x j < a j ∧ a j < y j := inner ⟨a,b,rfl⟩
  rw [op.frontier_eq]
  exact ⟨x,⟨hx,fun g => (lt_irrefl _) (e x g).1⟩,
    y,⟨hy,fun g => (lt_irrefl _) (e y g).2⟩,e,bd⟩

theorem inside_box {a : Space} {b : ℝ} (op : IsOpen M) (co : IsCompact (closure M))
    (cap : frontier M ⊆ Grid.box a b) : M ⊆ Grid.box a b := by
  intro p hp j
  obtain ⟨x,hx,y,hy,e,_⟩ := frontier_ends op co ⟨p,hp⟩ j
  exact ⟨((cap hx j).1.trans (e p hp).1.le), (e p hp).2.le.trans (cap hy j).2⟩

theorem projected_interval (op : IsOpen M) (co : IsCompact (closure M)) (c : IsConnected M)
    (j : Fin 3) :
    ∃ x ∈ frontier M, ∃ y ∈ frontier M, x j < y j ∧
      (fun z : Space => z j) '' M = Ioo (x j) (y j) := by
  obtain ⟨x,hx,y,hy,g,_⟩ := frontier_ends op co c.nonempty j
  obtain ⟨p,hp⟩ := c.nonempty
  refine ⟨x,hx,y,hy,(g p hp).1.trans (g p hp).2,Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨a,b,rfl⟩
    exact g a b
  intro r hr
  have l : x ∈ closure M := hx.1
  have u : y ∈ closure M := hy.1
  let f := fun z : Space => z j
  have con : Continuous f := continuous_apply _
  obtain ⟨v,hv,vr⟩ := (mem_closure_iff.mp l) (f ⁻¹' Iio r) (isOpen_Iio.preimage con) hr.1
  obtain ⟨w,hw,wr⟩ := (mem_closure_iff.mp u) (f ⁻¹' Ioi r) (isOpen_Ioi.preimage con) hr.2
  exact c.isPreconnected.intermediate_value vr wr con.continuousOn
    ⟨(show f v < r from hv).le,(show r < f w from hw).le⟩

theorem index_interval {x y : ℝ} (lt : x < y) (k : ℤ) :
    ((Ioo x y) ∩ Ioo (k:ℝ) (k+1)).Nonempty ↔ ⌊x⌋ ≤ k ∧ k < ⌈y⌉ := by
  rw [Int.lt_ceil]
  have h : ⌊x⌋ ≤ k ↔ x < (k:ℝ)+1 := by
    rw [← Int.lt_add_one_iff,Int.floor_lt]
    simp
  rw [h]
  constructor
  · rintro ⟨r,⟨g,t⟩,l,u⟩
    exact ⟨g.trans u,l.trans t⟩
  rintro ⟨a,b⟩
  obtain ⟨r,l,u⟩ := exists_between (show max x (k:ℝ) < min y (k+1) from
    max_lt (lt_min lt a) (lt_min b (by linarith)))
  exact ⟨r,⟨(max_lt_iff.mp l).1,(lt_min_iff.mp u).1⟩,(max_lt_iff.mp l).2,(lt_min_iff.mp u).2⟩

end SmallCover.Draft.Clip
