import SmallCover.Draft.MeshBox

/-! Topological part of the mark test, shared by spatial and planar grids. A boundary contact strictly inside an open cell suffices even at a single vertex. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set
theorem box_classification {X : Type*} [TopologicalSpace X] {P U : Set X}
    (reg : closure (interior P) = P) (op : IsOpen U) (conn : IsPreconnected U)
    {x : X} (sample : x ∈ U) {b : Prop}
    (classify : x ∉ frontier P → (b ↔ x ∈ interior P)) :
    (interior P ∩ U).Nonempty ↔ (frontier P ∩ U).Nonempty ∨ b := by
  have cl : IsClosed P := reg ▸ (isClosed_closure (s:=interior P))
  have pos : (frontier P ∩ U).Nonempty → (interior P ∩ U).Nonempty := by
    rintro ⟨y,hy,yu⟩
    have h : y ∈ closure (interior P) := by
      rw [reg]
      exact frontier_subset_iff_isClosed.mpr cl hy
    obtain ⟨z,a,b⟩ := mem_closure_iff.mp h _ op yu
    exact ⟨z,b,a⟩
  by_cases hit : (frontier P ∩ U).Nonempty
  · exact iff_of_true (pos hit) (.inl hit)
  rw [or_iff_right hit,classify (fun g => hit ⟨x,g,sample⟩)]
  refine ⟨?_,fun g => ⟨x,g,sample⟩⟩
  rintro ⟨y,hy,yu⟩
  have sub : U ⊆ interior P ∪ Pᶜ := by
    intro z hz
    by_cases m : z ∈ P
    · exact .inl (Classical.byContradiction fun h => hit ⟨z,⟨subset_closure m,h⟩,hz⟩)
    exact .inr m
  rcases sub sample with a|a
  · exact a
  obtain ⟨z,_,g,h⟩ := conn (interior P) Pᶜ isOpen_interior cl.isOpen_compl sub
    ⟨y,yu,hy⟩ ⟨x,sample,a⟩
  exact (h (interior_subset g)).elim

def cubeProduct (a : Point3) :=
  Ioo a.1 (a.1+1) ×ˢ (Ioo a.2.1 (a.2.1+1) ×ˢ Ioo a.2.2 (a.2.2+1))
theorem cube_eq (a : Point3) : strictCube a = cubeProduct a := by
  ext x; simp [strictCube,cubeProduct,and_assoc]
theorem cube_int (a : Point3) : interior (unitCube a) = strictCube a := by
  have eq : unitCube a =
      Icc a.1 (a.1+1) ×ˢ (Icc a.2.1 (a.2.1+1) ×ˢ Icc a.2.2 (a.2.2+1)) := by
    ext x; simp only [unitCube,mem_setOf_eq,mem_prod,mem_Icc,and_assoc]
  rw [eq,interior_prod_eq,interior_prod_eq,interior_Icc,interior_Icc,interior_Icc,cube_eq]
  rfl
theorem cube_conn (a : Point3) : IsPreconnected (strictCube a) := by
  rw [cube_eq]
  exact isPreconnected_Ioo.prod (isPreconnected_Ioo.prod isPreconnected_Ioo)

end SmallCover.Draft.Ray
