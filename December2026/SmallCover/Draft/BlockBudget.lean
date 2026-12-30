import SmallCover.Draft.ReleaseStream

/-! At most eight occupied unit blocks per old job, including jobs with faces exactly on grid planes. Supply the finite traversal type from the clipped input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
open Grid Stars Finset
variable {P : Set Space} {O : Finset (Set Space)} {b : ℕ}
  (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O)
include old cov

theorem benchmarks : ∃ v : Set Space → Space, ∀ x ∈ interior P, ∃ i ∈ O, x ∈ box (v i) b := by
  have e (B : Set Space) : ∃ a, B ∈ O → B ⊆ box a b := by
    by_cases h : B ∈ O
    · obtain ⟨a,_,_,_,_,k,rfl⟩ := old _ h
      exact ⟨a,fun _ => closure_minimal k (box_closed _ _)⟩
    exact ⟨0,fun m => (h m).elim⟩
  choose v g using e
  refine ⟨v,fun x hx => ?_⟩
  obtain ⟨i,m,k⟩ := Set.mem_iUnion₂.mp (cov (interior_subset hx))
  exact ⟨i,m,g _ m k⟩

theorem batch_number {I : Type} [Fintype I] {k : I → Coord} {A : I → Set Space}
    (G : Atoms (interior P) k A) (p : 0 < b) : (sortedBlocks (activeBlocks b k)).card ≤ 8*O.card := by
  obtain ⟨v,h⟩ := benchmarks old cov
  let R (i : Set Space) := univ.image (fun f : Fin 3 → Fin 2 =>
    fun j => ⌊v i j/(b:ℝ)⌋ + (f j).val)
  have bp : (0:ℝ) < b := by exact_mod_cast p
  have sub : activeBlocks b k ⊆ O.biUnion R := by
    intro u a
    obtain ⟨x,g⟩ := (G.stream_exact p).mp a
    obtain ⟨m,t⟩ := leaf_iff.mp g
    obtain ⟨i,z,r⟩ := h _ m
    have eq (j) : ⌊x j/(b:ℝ)⌋ = u j := Int.floor_eq_iff.mpr ⟨(t j).1.le,(t j).2⟩
    have hj (j) : ⌊v i j/(b:ℝ)⌋ ≤ u j ∧ u j ≤ ⌊v i j/(b:ℝ)⌋+1 := by
      rw [← eq]
      refine ⟨Int.floor_mono (div_le_div_of_nonneg_right (r j).1 bp.le),?_⟩
      have l := Int.floor_mono (div_le_div_of_nonneg_right (r j).2 bp.le)
      rwa [add_div,div_self bp.ne',Int.floor_add_one] at l
    let f (j) : Fin 2 := ⟨(u j - ⌊v i j/(b:ℝ)⌋).toNat,by have := hj j; omega⟩
    exact mem_biUnion.mpr ⟨i,z,mem_image.mpr ⟨f,mem_univ _,funext fun j => by
      dsimp [f]; have := hj j; omega⟩⟩
  apply card_image_le.trans
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  have t (i) (_ : i ∈ O) : (R i).card ≤ 8 := card_image_le.trans (by simp [Fintype.card_fun])
  simpa [mul_comm] using sum_le_sum t

theorem actual_atoms {C : Cutter} {D : Surface} (h : C.ok D) (hd : D.material = interior P) :
    Finite (Vertex C D) ∧ Atoms (interior P) (address C D) (interpret h) := by
  obtain ⟨v,g⟩ := benchmarks old cov
  exact ⟨vertex_finite h hd O v g,hd ▸ reconstructed h⟩
end Cursor

end SmallCover.Draft.Clip
