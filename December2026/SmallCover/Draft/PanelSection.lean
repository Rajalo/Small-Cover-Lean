import SmallCover.Draft.PanelStream
import SmallCover.Draft.GridApplication

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
open Clip Clip.Cursor Clip.Position Events Ray
attribute [local irreducible] Grid.zone

def Listing (V : View J) (p : 0 < b) (P : Set Space) (ε : ℝ) (K : ℕ) : Prop :=
  let f := zoom (0:Space) p
  let Y := f '' P
  let n := Fintype.card J
  ∃ (_inst : Fintype V.Vertex) (G : Atoms (interior Y) V.address V.patch),
    let s := sortedBlocks (activeBlocks b V.address)
    let L := arrivals G p s.card
    let job := fun j : Key3 => f.symm '' j.2
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧
      (interior (job j) ∩ (f.symm '' win 0 z)).Nonempty) ∧
    (∀ u, words n * sortCost (V.arrays (neighborhood b u) b) ≤ visitCost n b) ∧
    (∀ i ≤ s.card, V.nextBlock b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      (r+1-deadline s.card i.val)*visitCost n b + words n ≤ releaseCost n b) ∧
    s.card ≤ 8*K ∧ total n b s.card L.length ≤ K*releaseCost n b ∧
    L.length ≤ (b+1)^3*K ∧ (∀ j ∈ L, Good P (1+ε) (job j)) ∧
    (⋃ j ∈ L.toFinset, job j) = P ∧
    (∀ j ∈ L, ∃! v : V.Job b, V.readJob b v = j) ∧
    (∀ v : V.Job b, Complex3.MeshOf (V.render b v) (V.readJob b v).2 ∧
      (V.render b v).length ≤ cap n ^ 3)

theorem physical_listing (p : 0 < b) {ε : ℝ} (side : 1 ≤ ε*b) (co : IsCompact P)
    (reg : closure (interior P) = P) {V : View J}
    (h : V.describes (interior (zoom 0 p '' P))) {O : Finset (Set Space)}
    (k : 0 < O.card) (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    Listing V p P ε O.card := by
  let f := zoom (0:Space) p
  let Y := f '' P
  let Q := O.image fun A => f '' A
  have card : Q.card ≤ O.card := Finset.card_image_le
  have c : IsCompact Y := co.image f.continuous
  have rr : closure (interior Y) = Y := by
    unfold Y; rw [← Homeomorph.image_interior,← Homeomorph.image_closure,reg]
  have g : ∀ A ∈ Q, Good Y b A := by
    intro A m
    obtain ⟨Z,r,rfl⟩ := Finset.mem_image.mp m
    exact zoom_good _ p (old _ r)
  have cover : Y ⊆ covered Q := by
    rintro _ ⟨x,m,rfl⟩
    obtain ⟨A,a,u⟩ := mem_iUnion₂.mp (cov m)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ a,mem_image_of_mem f u⟩
  obtain ⟨inst,use,ord,nd,last,arr,v,limit,ok,tagged,all⟩ := h.listing c rr p g cover
  letI := inst
  refine ⟨inst,h.atoms,?_⟩
  intro s L job
  have valid (j) (hj : j ∈ L) : Good P (1+ε) (job j) := unzoom_good _ p side (ok j hj)
  have count := v.trans (Nat.mul_le_mul_left _ card)
  have length := limit.trans (Nat.mul_le_mul_left _ card)
  refine ⟨?_,V.neighborhood_work p,ord,nd,last,fun i => ⟨(arr i).1,per_release _ p _ _⟩,
    count,overall _ p k count length,length,valid,?_,tagged,fun z => ⟨h.render c z,V.mesh_size z⟩⟩
  · intro z j
    apply (use z j).trans
    apply and_congr Iff.rfl
    rw [show job j = f.symm '' j.2 from rfl,← f.symm.image_interior,
      ← Set.image_inter f.symm.injective,Set.image_nonempty]
  refine Subset.antisymm (iUnion₂_subset fun j m =>
    good_inside (valid j (List.mem_toFinset.mp m)) co.isClosed) ?_
  intro x hx
  obtain ⟨j,hj,w⟩ := mem_iUnion₂.mp (all (mem_image_of_mem f hx))
  exact mem_iUnion₂.mpr ⟨j,hj,_,w,f.symm_apply_apply x⟩

/-- Section 4 under the mesh-time waiver. The exponent of b is six.
The input and output use the same axes with the output coordinates
recorded in units of 1/b. There is no plane-clipping input. -/
theorem section_four {n : ℕ} [NeZero n] {M : Fin n → Grid.Triple}
    (T : Triangulated M (charts '' P)) (co : IsCompact P) (inc : FaceIncidence M)
    {ε : ℝ} (pos : 0 < ε) (le : ε ≤ 1) {O : Finset (Set Space)} (k : 0 < O.card)
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let b := density ε
    let p := density_pos pos le
    let V := (mesh M b).opened
    V.describes (interior (zoom 0 p '' P)) ∧ Listing V p P ε O.card ∧
      releaseCost n b ≤ (29 * (words n * units n * (units n + 6 + 1))) * b^6 * lg b := by
  intro b p V
  have r := T.regular
  rw [← charts.image_interior,← charts.image_closure] at r
  have reg : closure (interior P) = P := Set.image_injective.mpr charts.injective r
  have h := (scale T co inc p).opened
  exact ⟨h,physical_listing p (parameters pos le pos le).2.2.2.1 co reg h k old cov,release_shape n b⟩

end View
end SmallCover.Draft.Panels

