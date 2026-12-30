import SmallCover.Draft.LocalEnqueue

/-! The list is a mathematical log of appends to the FIFO queue. A consumer needs only its unread suffix. The next item exists by the next deadline. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Finset
namespace Cursor
variable {I : Type} [Fintype I] {P : Set Space} {k : I → Coord} {A : I → Set Space}
  (G : Atoms (interior P) k A) {b : ℕ} (p : 0 < b)

def arrivals : ℕ → List Key3
  | 0 => []
  | m+1 => arrivals m ++
    if h : m < (sortedBlocks (activeBlocks b k)).card then
      (incoming G p (visit (activeBlocks b k) ⟨m,h⟩)).toList
    else []

theorem earlier {m n} (l : m ≤ n) : (arrivals G p m).IsPrefix (arrivals G p n) := by
  induction l with
  | refl => exact ⟨[],by simp⟩
  | step _ ih => exact ih.trans (by rw [arrivals]; exact List.prefix_append _ _)

theorem queue_exact (m) (l : m ≤ (sortedBlocks (activeBlocks b k)).card) :
    (arrivals G p m).Nodup ∧ (arrivals G p m).toFinset = seen G p m := by
  induction m with
  | zero =>
    refine ⟨List.nodup_nil,?_⟩
    ext j; simp [seen_iff,arrivals]
  | succ m ih =>
    obtain ⟨d,e⟩ := ih (by omega)
    rw [arrivals,dif_pos (show m < _ from l)]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨d,nodup_toList _,List.disjoint_left.mpr ?_⟩
      intro j r t
      have w := ((incoming_iff G p _ _).mp (mem_toList.mp t)).2
      exact w (e ▸ List.mem_toFinset.mpr r)
    ext j
    rw [List.toFinset_append,e,mem_union,List.mem_toFinset,mem_toList,incoming_iff]
    have sub : seen G p m ⊆ seen G p (m+1) := seen_mono G p (by omega)
    exact ⟨fun a => a.elim (fun t => sub t) And.left,
      fun a => or_iff_not_imp_left.mpr (fun n => ⟨a,n⟩)⟩

variable {O : Finset (Set Space)} (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O)
include old cov in
theorem fifo :
    let n := (sortedBlocks (activeBlocks b k)).card
    let L := arrivals G p n
    L.Nodup ∧ L.toFinset = G.solution p ∧ deadline n L.length = n ∧
      ∀ i : Fin L.length, let m := deadline n (i.val+1)
        m ≤ deadline n i.val + 27 ∧
        ∃ h : i.val < (arrivals G p m).length, (arrivals G p m)[i.val] = L[i.val] := by
  intro n L
  let F := (G.layout p).policy
  obtain ⟨_,a,c⟩ := G.eight_colors p old cov
  have t (m) (e : m ≤ n) : m ≤ 27*(arrivals G p m).length := by
    obtain ⟨w,r⟩ := queue_exact G p m e
    rw [← List.toFinset_card_of_nodup w,r]
    apply queued F _ (visit_inj _) _ _ m e
    intro i
    obtain ⟨v,_,g⟩ := mem_image.mp ((visit_all _ _).mpr ⟨i,rfl⟩)
    obtain ⟨j,s,y⟩ := a v
    exact ⟨j,s,G.block_jobs.mpr ⟨v,g,y⟩⟩
  obtain ⟨d,r⟩ := queue_exact G p n le_rfl
  refine ⟨d,r.trans ?_,min_eq_left (t n le_rfl),?_⟩
  · ext j
    rw [seen_iff]
    refine ⟨And.left,fun s => ?_⟩
    obtain ⟨v,e⟩ := c j s
    obtain ⟨i,g⟩ := (visit_all (activeBlocks b k) _).mp (mem_image_of_mem _ (mem_univ v))
    exact ⟨s,i,i.isLt,G.block_jobs.mpr ⟨v,g.symm,e⟩⟩
  intro i m
  have mn : m ≤ n := min_le_left _ _
  have h : i.val < (arrivals G p m).length := by
    by_cases g : n ≤ 27*(i.val+1)
    · rw [show m = n from min_eq_left g]; exact i.isLt
    have l := t m mn
    rw [show m = 27*(i.val+1) from min_eq_right (by omega)] at l ⊢
    omega
  exact ⟨(spacing n i.val).2.2,h,(earlier G p mn).getElem h⟩
end Cursor

end SmallCover.Draft.Clip
