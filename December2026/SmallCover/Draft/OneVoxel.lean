import SmallCover.Draft.ShiftedListing
import SmallCover.Draft.PhysicalUnits

/-! A block answer can be filtered to one elementary voxel. In the proof, positive volume means nonempty interior, equivalently the existence of a ball in the intersection. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Finset
attribute [local irreducible] Grid.zone
variable {I : Type} [Fintype I] {P : Set Space} {k : I → Coord} {A : I → Set Space}
  (G : Atoms (interior P) k A) {b : ℕ} (p : 0 < b)

def lookupVoxel (z : Coord) :=
  let u := owner b z
  let policy := (G.layout p).policy
  (policy.run (activeBlocks b k ∩ zone u 8) 8 ∩ policy.incident u).filter fun j =>
    ∃ i, k i = z ∧ j ∈ G.jobRow b i

theorem voxel_query {O : Finset (Set Space)} (reg : closure (interior P) = P)
    (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O)
    (z : Coord) (j : Key3) :
    j ∈ lookupVoxel G p z ↔ j ∈ G.solution p ∧ (interior j.2 ∩ win 0 z).Nonempty := by
  simp only [lookupVoxel,← G.query_solution p,Finset.mem_filter,Finset.mem_inter]
  constructor
  · rintro ⟨⟨m,_⟩,i,rfl,h⟩
    obtain ⟨x,hx⟩ := (G.conn3 i).nonempty
    have op : IsOpen (A i) := by
      obtain ⟨_,_,a⟩ := G.component i
      rw [a]; exact (isOpen_interior.inter (win_open _ _)).connectedComponentIn
    exact ⟨m,x,interior_maximal (G.site h).2.1 op hx,(G.inside i hx).2⟩
  rintro ⟨m,x,hx,hv⟩
  obtain ⟨w,hw⟩ := (G.eight_colors p old cov).2.2 j m
  obtain ⟨y,_,eq,_⟩ := (G.job_mem w j).mp hw
  have cl : IsClosed P := reg ▸ isClosed_closure
  have xp : x ∈ interior P := interior_mono (good_inside (G.site hw).2.2 cl) hx
  have off := (voxel_floor hv).2
  obtain ⟨i,hi⟩ := mem_iUnion.mp (G.cover ⟨xp,off⟩)
  have e : k i = z := (voxel_floor (G.inside i hi).2).1.symm.trans (voxel_floor hv).1
  have h : x ∈ region P b j.1 y := eq ▸ interior_subset hx
  have winx := base_off_window off h
  have sub : A i ⊆ interior P ∩ win b j.1 := fun u hu =>
    ⟨(G.inside i hu).1,voxel_inside (G.inside i hi).2 winx (G.inside i hu).2⟩
  have g : j ∈ G.jobRow b i := by
    rw [G.job_mem]
    refine ⟨x,⟨xp,winx⟩,eq.trans (same_region ⟨xp,off⟩ h),?_⟩
    rw [eq,same_region ⟨xp,off⟩ h]
    exact ((G.conn3 i).isPreconnected.subset_connectedComponentIn hi sub).trans subset_closure
  exact ⟨⟨m,G.block_jobs.mpr ⟨i,congrArg (owner b) e,g⟩⟩,i,e,g⟩

end SmallCover.Draft.Clip.Position
