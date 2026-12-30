import SmallCover.Draft.PanelCharges

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
open Clip Clip.Cursor Clip.Position
attribute [local irreducible] Grid.zone
variable {V : View J} {O : Finset (Set Space)}

theorem describes.listing (h : V.describes (interior P)) (co : IsCompact P)
    (reg : closure (interior P) = P) (p : 0 < b)
    (old : ∀ A ∈ O, Good P b A) (cov : P ⊆ covered O) :
    ∃ _inst : Fintype V.Vertex,
    let G := h.atoms
    let s := sortedBlocks (activeBlocks b V.address)
    let L := arrivals G p s.card
    (∀ z j, j ∈ lookupVoxel G p z ↔ j ∈ L.toFinset ∧ (interior j.2 ∩ win 0 z).Nonempty) ∧
    (∀ i ≤ s.card, V.nextBlock b (before s i) = atRank s i) ∧
    L.Nodup ∧ deadline s.card L.length = s.card ∧
    (∀ i : Fin L.length, let r := deadline s.card (i.val+1)
      (∃ w : i.val < (arrivals G p r).length, (arrivals G p r)[i.val] = L[i.val]) ∧
      r ≤ deadline s.card i.val + 27) ∧
    s.card ≤ 8*O.card ∧ L.length ≤ (b+1)^3*O.card ∧ (∀ j ∈ L, Good P ((b:ℝ)+1) j.2) ∧
    (∀ j ∈ L, ∃! v : V.Job b, V.readJob b v = j) ∧ P ⊆ ⋃ j ∈ L.toFinset, j.2 := by
  letI : Finite V.Vertex := h.finite old cov
  letI : Fintype V.Vertex := Fintype.ofFinite _
  refine ⟨inferInstance,?_⟩
  intro G s L
  obtain ⟨d,e,l,m⟩ := fifo G p old cov
  have z := G.selected_cover reg p old cov
  have v : L.toFinset = G.solution p := e
  have sz : L.length ≤ (b+1)^3*O.card := by
    rw [← List.toFinset_card_of_nodup d,v]
    exact z.1
  have hit (j) (q : j ∈ L) : j ∈ G.solution p := by rw [← v]; exact List.mem_toFinset.mpr q
  refine ⟨?_,?_,d,l,fun i => ⟨(m i).2,(m i).1⟩,batch_number old cov G p,sz,
    fun j q => z.2.1 j (hit j q),?_,?_⟩
  · intro a j
    rw [v,voxel_query G p reg old cov]
  · intro i a
    rw [before,dif_pos a]
    exact ranked _ (h.stream co reg p) i a
  · intro j w
    obtain ⟨i,y⟩ := (G.eight_colors p old cov).2.2 j (hit j w)
    obtain ⟨x,o,u,_⟩ := (G.job_mem i j).mp y
    exact h.names j ⟨x,o,u⟩
  rw [v]; exact z.2.2

end View
end SmallCover.Draft.Panels
