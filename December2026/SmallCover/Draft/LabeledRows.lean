import SmallCover.Draft.ColorRun

/-! Rows backed by actual voxel components. A job key retains both the integer window and the component set, including when two placements have the same geometric body. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set
abbrev Key3 := Index 3 × Set (Pt 3)
variable {I : Type} {P : Set (Pt 3)} {b : ℕ} {k : I → Index 3}
  {A : I → Set (Pt 3)} (H : Atoms (interior P) k A)
include H

theorem Atoms.conn3 (i : I) : IsConnected (A i) := by
  obtain ⟨p,h,e⟩ := H.component i
  rw [e]
  exact isConnected_connectedComponentIn_iff.mpr h

theorem Atoms.row_finite (b : ℕ) (i : I) : (incident P b (A i)).Finite := by
  by_contra inf
  have g := atom_count b (H.conn3 i) (H.inside i)
  rw [Set.Infinite.ncard inf] at g
  exact (by positivity : 0 < (b+1)^3).ne g

omit H in
def Atoms.jobRow (H : Atoms (interior P) k A) (b : ℕ) (i : I) : Finset Key3 :=
  (H.row_finite b i).toFinset

theorem Atoms.job_mem (i : I) (j : Key3) :
    j ∈ H.jobRow b i ↔ j ∈ incident P b (A i) := by simp [Atoms.jobRow]

theorem Atoms.row_degree (b : ℕ) (i : I) : (H.jobRow b i).card = (b+1)^3 := by
  rw [Atoms.jobRow,← Set.ncard_eq_toFinset_card _ (H.row_finite b i)]
  exact atom_count b (H.conn3 i) (H.inside i)

theorem Atoms.site {i : I} {j : Key3} (g : j ∈ H.jobRow b i) :
    insideGrid b j.1 (k i) ∧ A i ⊆ j.2 ∧ Good P ((b:ℝ)+1) j.2 := by
  obtain ⟨p,hp⟩ := (H.conn3 i).nonempty
  obtain ⟨y,_,e,sub⟩ := (H.job_mem i j).mp g
  have off := H.inside_off i hp
  have pm : p ∈ region P b j.1 y := e ▸ sub hp
  have winp := base_off_window off.2 pm
  have w := voxel_inside (H.inside i hp).2 winp
  refine ⟨inside_iff.mp (send_iff.mp (copied_atom.mpr w)),sub,batch_good off ?_⟩
  obtain ⟨l,el⟩ := (placements off.2 _).mp winp
  refine Finset.mem_image.mpr ⟨l,Finset.mem_univ _,?_⟩
  rw [el]
  exact (e.trans (same_region off pm)).symm

omit H in
theorem rounded_key {B : Set (Pt 3)} (old : Good P b B) :
    ∃ j : Key3, B ⊆ j.2 ∧ ∃ y ∈ interior P ∩ win b j.1, j.2 = region P b j.1 y := by
  obtain ⟨T,sub,g⟩ := rounded_job old
  obtain ⟨_,U,op,con,ip,_,rfl⟩ := old
  obtain ⟨x,hx⟩ := con.nonempty
  obtain ⟨p,hp,off⟩ := mem_closure_iff.mp (dense_off x) U op hx
  obtain ⟨l,_,e⟩ := Finset.mem_image.mp (g p (subset_closure hp) ⟨ip hp,off⟩)
  exact ⟨(pos p l,T),sub,p,⟨ip hp,(placements off _).mpr ⟨l,rfl⟩⟩,e.symm⟩

theorem Atoms.benchmark_keys {O : Finset (Set (Pt 3))} (old : ∀ B ∈ O, Good P b B)
    (cov : P ⊆ covered O) :
    ∃ T : Finset Key3, T.card ≤ O.card ∧ ∀ i, (T ∩ H.jobRow b i).Nonempty := by
  choose R e using fun B : O => rounded_key (old _ B.property)
  refine ⟨Finset.univ.image R,Finset.card_image_le.trans (by simp),?_⟩
  intro i
  obtain ⟨x,hx⟩ := (H.conn3 i).nonempty
  have off := H.inside_off i hx
  obtain ⟨B,hB,hit⟩ := mem_iUnion₂.mp (cov (interior_subset off.1))
  let v : O := ⟨B,hB⟩
  obtain ⟨sub,y,hy,eq⟩ := e v
  have pm : x ∈ region P b (R v).1 y := eq ▸ sub hit
  have a := voxel_inside (H.inside i hx).2 (base_off_window off.2 pm)
  have c : A i ⊆ interior P ∩ win b (R v).1 :=
    fun _ h => ⟨(H.inside i h).1,a (H.inside i h).2⟩
  refine ⟨R v,Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
    (H.job_mem i _).mpr ⟨y,hy,eq,?_⟩⟩⟩
  rw [eq,same_region off pm]
  exact ((H.conn3 i).isPreconnected.subset_connectedComponentIn hx c).trans subset_closure

end SmallCover.Draft.Grid
