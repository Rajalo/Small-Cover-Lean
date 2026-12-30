import SmallCover.Draft.PhysicalStream
import SmallCover.Draft.OneVoxel
import SmallCover.Draft.FixedDegree

/-! Physical-coordinate statement of the grid listing and random access guarantee. A supplied oriented mesh is required to describe the transformed input. The algorithm never uses the comparison solution. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Finset Cursor
attribute [local irreducible] Grid.zone
variable {m b : ℕ} {M : Fin m → Grid.Triple} {P : Set Space} {D : Surface}

theorem prepared (F : Capper) (S : Simplicial M (interior P)) (p : 0 < b)
    (e : Embedded D) (d : D.material = interior (setup M p '' P)) :
    F.single.cutter.ok D := by
  apply ready F.single (scale_simplicial p S) e
  rw [actual_move,Homeomorph.image_interior,d]

theorem physical_grid (F : Capper) (S : Simplicial M (interior P)) (p : 0 < b)
    (e : Embedded D) (d : D.material = interior (setup M p '' P)) (sz : D.n = m)
    (n : 0 < m) (reg : closure (interior P) = P)
    {ε : ℝ} (side : 1 ≤ ε*b) {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let C := F.single.cutter
    let h := prepared F S p e d
    let f := setup M p
    let Y := f '' P
    let T := delay C m b
    ∃ (_inst : Fintype (Vertex C D)) (G : Atoms (interior Y) (address C D) (interpret h)),
    let s := sortedBlocks (activeBlocks b (address C D))
    let L := arrivals G p s.card
    let job := fun j : Key3 => f.symm '' j.2
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧
      (interior (job j) ∩ (f.symm '' win 0 z)).Nonempty) ∧
    (∀ u, batchCost C D (neighborhood b u) b ≤ haloFactor C*b^6*m*lg (b*m)) ∧
    (∀ i ≤ s.card, three C D b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      (∑ j ∈ Ico (deadline s.card i.val) (r+1), tick C D b (before s j))+1 ≤ T) ∧
    tick C D b (before s s.card)+1 ≤ T ∧
    s.card ≤ 8*O.card ∧ bill C D b s + L.length ≤ O.card*T ∧
    L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P := by
  intro C h f Y T
  let Q := O.image fun A => f '' A
  have dn : 0 < D.n := sz.symm ▸ n
  have rr : closure (interior Y) = Y := setup_regular _ _ reg
  obtain ⟨card,g,cover⟩ := setup_cover M p old cov
  obtain ⟨inst,G,use,ord,nd,list,last,arr,tickEnd,v,billQ,limit,ok,all⟩ :=
    mesh_listing h d dn p g cover rr
  letI := inst
  refine ⟨inst,G,?_⟩
  intro s L job
  have td : T = delay C D.n b := by rw [sz]
  have valid (j) (hj : j ∈ L) : Good P (1+ε) (job j) :=
    unzoom_good _ p side (ok j hj)
  refine ⟨?_,?_,ord,nd,last,?_,tickEnd.trans_eq td.symm,v.trans (Nat.mul_le_mul_left _ card),
    ?_,limit.trans (Nat.mul_le_mul_left _ card),valid,?_⟩
  · intro z j
    change _ ↔ j ∈ (arrivals G p s.card).toFinset ∧ _
    rw [list,voxel_query G p rr g cover,show job j = f.symm '' j.2 from rfl,
      ← Homeomorph.image_interior,← Set.image_inter f.symm.injective,Set.image_nonempty]
  · intro u
    rw [← sz]
    exact (use u).2
  · rw [td]; exact arr
  · rw [td]
    apply billQ.trans
    apply le_trans _ (total_delay C dn p k)
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_left _ card)))
      (Nat.mul_le_mul_left _ card)
  refine Subset.antisymm (iUnion₂_subset fun j m =>
    good_inside (valid j (List.mem_toFinset.mp m)) (reg ▸ isClosed_closure : IsClosed P)) ?_
  intro x hx
  obtain ⟨j,hj,v⟩ := mem_iUnion₂.mp (all (mem_image_of_mem f hx))
  exact mem_iUnion₂.mpr ⟨j,hj,_,v,f.symm_apply_apply x⟩

end SmallCover.Draft.Clip.Position
