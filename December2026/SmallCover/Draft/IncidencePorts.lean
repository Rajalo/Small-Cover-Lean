import SmallCover.Draft.IncidenceGraph

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
omit [DecidableEq C] in
theorem thin (F : ↥N) (x : C) (j : Fin (d+1)) :
    ∃ A : Finset (Point N d), A.card ≤ 2 ∧ ∀ y, adj (Arc N d) (link F x j) y → y ∈ A := by
  let prev : Point N d := if h : j.val = 0 then item x else link F x ⟨j.val-1,by omega⟩
  let next : Point N d := if h : j.val < d then link F x ⟨j.val+1,by omega⟩ else demand F
  refine ⟨{prev,next},card_le_two,?_⟩
  intro y h
  rw [mem_insert,mem_singleton]
  rcases h with a|a
  · right
    cases a with
    | step _ _ i k _ e =>
      unfold next
      rw [dif_pos (by omega)]
      congr 1;exact Fin.ext e.symm
    | last => simp [next]
  left
  cases a with
  | first => simp [prev]
  | step _ _ i k _ e =>
    unfold prev
    rw [dif_neg (by omega)]
    congr 1;apply Fin.ext;dsimp;omega

def low (r : ℕ) (a : Point N d) := ¬hub a ∨ (¬candidate a ∧ d ≤ 2*r+1)
omit [DecidableEq C] in
theorem few (rank : rankAtMost N d) {a : Point N d} (l : low r a) :
    ∃ A : Finset (Point N d), A.card ≤ 2*r+3 ∧ ∀ y, adj (Arc N d) a y → y ∈ A := by
  rcases a with _|(_|F|⟨F,x,i⟩)
  · refine ⟨∅,by simp,?_⟩
    rintro y (h|h) <;> cases h
  · rename_i x
    have z : candidate (d:=d) (N:=N) (item x) := ⟨_,rfl⟩
    exact (l.elim (fun g => g (Or.inl z)) (fun g => g.1 z)).elim
  · obtain ⟨_,s⟩ := Or.resolve_left l (fun k => k (Or.inr ⟨_,rfl⟩))
    refine ⟨F.val.image (fun x => link F x (Fin.last d)),
      card_image_le.trans ((rank _ F.property).trans (by omega)),?_⟩
    rintro y (h|h)
    · cases h
    cases h with
    | last _ x h => exact mem_image.mpr ⟨_,h,rfl⟩
  obtain ⟨A,t,k⟩ := thin F x i
  exact ⟨A,by omega,k⟩

namespace Model
variable (H : Model (Arc N d) V E r)
def incident (v : V) := univ.filter fun e => v = H.src e ∨ v = H.dst e
def lowEdges (v : V) := if low r (H.branch v) then H.incident v else ∅
def other := univ.filter fun e => ¬(candidate (H.branch (H.src e)) ∧ candidate (H.branch (H.dst e)))

omit [Fintype V] [DecidableEq C] in
theorem light (rank : rankAtMost N d) (v : V) : (H.lowEdges v).card ≤ 2*r+3 := by
  unfold lowEdges
  split
  · rename_i l
    obtain ⟨A,t,g⟩ := few rank l
    apply le_trans _ t
    exact card_le_card_of_injOn (H.port v)
      (fun e h => g _ (H.next v e (mem_filter.mp h).2))
      (fun e a f b => H.unique v e f (mem_filter.mp a).2 (mem_filter.mp b).2)
  simp

theorem small (rank : rankAtMost N d) :
    H.other.card ≤ Fintype.card V * (2*r+3) := by
  have sub : H.other ⊆ univ.biUnion H.lowEdges := by
    intro e m
    have h := (mem_filter.mp m).2
    have l : low r (H.branch (H.src e)) ∨ low r (H.branch (H.dst e)) := by
      by_contra no
      obtain ⟨a,b⟩ := not_or.mp no
      have s : hub (H.branch (H.src e)) := by_contradiction fun g => a (Or.inl g)
      have t : hub (H.branch (H.dst e)) := by_contradiction fun g => b (Or.inl g)
      obtain ⟨n,p,q⟩ := H.path e
      have z := separation s t (fun g => H.distinct e (H.inj g)) q
      exact h ⟨by_contradiction fun u => a (Or.inr ⟨u,by omega⟩),
        by_contradiction fun u => b (Or.inr ⟨u,by omega⟩)⟩
    rcases l with h|h
    · exact mem_biUnion.mpr ⟨H.src e,mem_univ _,by simp [lowEdges,h,incident]⟩
    exact mem_biUnion.mpr ⟨H.dst e,mem_univ _,by simp [lowEdges,h,incident]⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=univ) (fun v _ => H.light rank v)

end Model
end SmallCover.Draft.Logic.Stretch


