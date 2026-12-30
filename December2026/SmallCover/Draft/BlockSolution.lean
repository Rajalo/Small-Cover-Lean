import SmallCover.Draft.BlockLayout

/-! The same solution attains the approximation bound on the continuous solid, supports local queries and is output exactly once per job by the spaced schedule. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set
variable {I : Type} [Fintype I] {P : Set (Pt 3)} {b : ℕ} {k : I → Index 3}
  {A : I → Set (Pt 3)} (H : Atoms (interior P) k A) {O : Finset (Set (Pt 3))}

theorem Atoms.selected_cover (reg : closure (interior P) = P) (hb : 0 < b)
    (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O) :
    (H.solution hb).card ≤ (b+1)^3 * O.card ∧
      (∀ j ∈ H.solution hb, Good P ((b:ℝ)+1) j.2) ∧
      P ⊆ ⋃ j ∈ H.solution hb, j.2 := by
  obtain ⟨size,h,g⟩ := H.eight_colors hb old cov
  have ok (j) (hj : j ∈ H.solution hb) : Good P ((b:ℝ)+1) j.2 := by
    obtain ⟨_,e⟩ := g _ hj
    exact (H.site e).2.2
  refine ⟨size,ok,?_⟩
  have sub : (⋃ i, A i) ⊆ ⋃ j ∈ H.solution hb, j.2 := by
    apply iUnion_subset
    intro i
    obtain ⟨j,hj,m⟩ := h i
    exact (H.site m).2.1.trans (fun _ f => mem_iUnion₂.mpr ⟨j,hj,f⟩)
  have cl : IsClosed (⋃ j ∈ H.solution hb, j.2) := isClosed_biUnion_finset fun j hj => by
    obtain ⟨_,_,_,_,_,_,e⟩ := ok j hj
    rw [e]
    exact isClosed_closure
  exact reg.symm.subset.trans (closure_minimal
    ((H.dense isOpen_interior).trans (closure_minimal sub cl)) cl)

theorem Atoms.query_solution (hb : 0 < b) (u : Block) :
    let G := (H.layout hb).policy
    H.solution hb ∩ G.incident u =
      G.run (activeBlocks b k ∩ zone u 8) 8 ∩ G.incident u :=
  recover_incident _ _ _

theorem Atoms.schedule_solution (hb : 0 < b) (old : ∀ B ∈ O, Good P b B)
    (cov : P ⊆ covered O) {n : ℕ} (v : Fin n → Block) (inj : Function.Injective v)
    (list : ∀ u, u ∈ activeBlocks b k ↔ ∃ i, v i = u) :
    let G := (H.layout hb).policy
    let S := H.solution hb
    let Q := fun r => pending G v S (deadline n r)
    issue Q S.card = S ∧ deadline n S.card = n ∧
      ∀ r < S.card, ∃ j ∈ Q (r+1), j ∉ issue Q r ∧ issue Q (r+1) = insert j (issue Q r) := by
  obtain ⟨_,h,g⟩ := H.eight_colors hb old cov
  apply output_schedule _ v inj
  · intro i
    obtain ⟨l,_,el⟩ := Finset.mem_image.mp ((list (v i)).mpr ⟨i,rfl⟩)
    obtain ⟨j,hj,e⟩ := h l
    exact ⟨j,hj,H.block_jobs.mpr ⟨l,el,e⟩⟩
  intro j hj
  obtain ⟨l,e⟩ := g _ hj
  obtain ⟨i,ei⟩ := (list _).mp (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  exact ⟨i,H.block_jobs.mpr ⟨l,ei.symm,e⟩⟩

end SmallCover.Draft.Grid
