import SmallCover.Draft.SimpleReduction

/-! A hand-sized example of the executable construction. The open
hole is (2,8) × (1,4) in units of one fifth. The new simple domain
has disconnected partition optimum exactly two. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


def ringDemo : Drawing :=
  ⟨2,5,[((0,0),(10,1)),((0,4),(10,5)),((0,0),(2,5)),((8,0),(10,5))]⟩

def four : Set Rect :=
  {((0,0),(10,1))} ∪ {((0,0),(2,5))} ∪ {((0,4),(10,5))} ∪ {((8,0),(10,5))}

theorem ring_entries : entries ringDemo.faces = four := by
  ext e
  simp [ringDemo,entries,four,or_comm,or_left_comm,or_assoc]

theorem ring_suitable : Suitable ringDemo := by
  refine ⟨by decide,?_,?_,?_⟩
  · rw [ring_entries]; norm_num [four,positive]
  · rw [ring_entries]; norm_num [four,noOpposite]
  rw [ring_entries]
  simp only [four,material_union,one_face]
  refine IsConnected.union ⟨(10,5),.inr ?_,?_⟩ ?_ (box_connected (by norm_num [valid]))
  · simp only [box,mem_union,mem_prod,mem_Icc]; norm_num
  · simp only [box,mem_union,mem_prod,mem_Icc]; norm_num
  refine IsConnected.union ⟨(0,5),.inr ?_,?_⟩ ?_ (box_connected (by norm_num [valid]))
  · simp only [box,mem_union,mem_prod,mem_Icc]; norm_num
  · simp only [box,mem_union,mem_prod,mem_Icc]; norm_num
  exact IsConnected.union ⟨(1,1),by simp only [box,mem_union,mem_prod,mem_Icc]; norm_num,by simp only [box,mem_union,mem_prod,mem_Icc]; norm_num⟩
    (box_connected (by norm_num [valid])) (box_connected (by norm_num [valid]))

theorem ring_boxes : HasBoxes 1 ringDemo.region 2 ∧
    ∀ L, HasBoxes 1 ringDemo.region L → 2 ≤ L := by
  change HasBoxes 1 (unitImage 5 (material (entries ringDemo.faces))) 2 ∧
    ∀ L, HasBoxes 1 (unitImage 5 (material (entries ringDemo.faces))) L → _
  simp only [ring_entries,normalized_boxes (by decide : (0:ℤ) < 5),four,material_union,one_face]
  constructor
  · refine ⟨![(0,0),(5,0)],?_⟩
    intro p h
    have s : 0 ≤ p.1 ∧ p.1 ≤ 10 ∧ 0 ≤ p.2 ∧ p.2 ≤ 5 := by
      simp only [box,mem_union,mem_prod,mem_Icc] at h; push_cast at h
      rcases h with ((h|h)|h)|h <;> exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    rcases le_total p.1 5 with h|h
    · exact ⟨0,by norm_num [Sq]; exact ⟨s.1,h,s.2.2⟩⟩
    · exact ⟨1,by norm_num [Sq]; exact ⟨h,s.2⟩⟩
  rintro L ⟨u,g⟩
  obtain ⟨i,hi⟩ := g (0,0) (.inl (.inl (.inl (by simp only [box,mem_prod,mem_Icc]; norm_num))))
  obtain ⟨j,hj⟩ := g (10,0) (by simp only [box,mem_union,mem_prod,mem_Icc]; norm_num)
  by_contra h
  have eq : i = j := by apply Fin.ext; omega
  rw [eq] at hi
  norm_num [Sq] at hi hj
  linarith

theorem ring_optimum : simple (simplify ringDemo).region ∧
    discoPartition 1 (simplify ringDemo).region 2 ∧
    ∀ L, HasBoxes 1 (simplify ringDemo).region L → 2 ≤ L := by
  obtain ⟨s,_,h⟩ := simplify_correct ring_suitable
  exact ⟨s,(h 2).2.2.mpr ring_boxes.1,fun L u => ring_boxes.2 L ((h L).1.mp u)⟩

end SmallCover.Draft.Mesh.Bars



