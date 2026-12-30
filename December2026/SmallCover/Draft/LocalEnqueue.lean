import SmallCover.Draft.StreamOrder
import SmallCover.Draft.HaloGrid

/-! A first encounter is recognizable entirely in the current halo. No table of previously issued jobs is used. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Finset
attribute [local irreducible] Grid.zone
namespace Cursor
variable {I : Type} [Fintype I] {P : Set Space} {k : I → Coord} {A : I → Set Space}
  (G : Atoms (interior P) k A) {b : ℕ} (p : 0 < b)
def incoming (u : Block) :=
  let F := (G.layout p).policy
  let W := activeBlocks b k ∩ zone u 8
  (F.run W 8 ∩ F.incident u).filter fun j =>
    ∀ w ∈ zone u 1, j ∈ F.incident w → pack u ≤ pack w

def seen (m : ℕ) :=
  pending (G.layout p).policy (visit (activeBlocks b k)) (G.solution p) m

theorem seen_iff (m : ℕ) (j) :
    j ∈ seen G p m ↔ j ∈ G.solution p ∧ ∃ i, i.val < m ∧
      j ∈ (G.layout p).policy.incident (visit (activeBlocks b k) i) := by
  simp [seen,pending,visits]

theorem incoming_iff (i : Fin (sortedBlocks (activeBlocks b k)).card) (j) :
    j ∈ incoming G p (visit (activeBlocks b k) i) ↔
      j ∈ seen G p (i.val+1) ∧ j ∉ seen G p i.val := by
  let L := activeBlocks b k
  let u := visit L i
  let F := (G.layout p).policy
  unfold incoming
  simp only [← G.query_solution p,mem_filter,mem_inter,seen_iff]
  constructor
  · rintro ⟨⟨s,m⟩,a⟩
    refine ⟨⟨s,i,by omega,m⟩,?_⟩
    rintro ⟨_,r,hr,g⟩
    have z := (zone_exact _ _ _).mpr (F.near _ _ _ m g)
    exact not_le_of_gt ((visit_mono L) (show r < i from hr)) (a _ z g)
  rintro ⟨⟨s,r,hr,g⟩,n⟩
  have e : r = i := by
    by_contra v
    exact n ⟨s,r,by omega,g⟩
  subst r
  refine ⟨⟨s,g⟩,?_⟩
  intro w _ a
  obtain ⟨t,h,_⟩ := G.block_jobs.mp a
  obtain ⟨r,rfl⟩ := (visit_all L w).mp (mem_image.mpr ⟨t,mem_univ _,h⟩)
  apply le_of_not_gt
  intro lt
  exact n ⟨s,r,(visit_mono L).lt_iff_lt.mp lt,a⟩

theorem seen_mono {m n} (h : m ≤ n) : seen G p m ⊆ seen G p n := by
  intro j a
  obtain ⟨s,i,l,g⟩ := (seen_iff G p _ _).mp a
  exact (seen_iff G p _ _).mpr ⟨s,i,l.trans_le h,g⟩
end Cursor

end SmallCover.Draft.Clip
