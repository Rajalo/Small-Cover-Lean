import SmallCover.Draft.VisitOrder

/-! The rank ordering is used only for the proof. The cursor starts at none and produces precisely its entries, then none. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Finset Grid
namespace Cursor
variable {α : Type} [LinearOrder α] (s : Finset α)
def prior (m : ℕ) (h : m ≤ s.card) : Option α :=
  if z : m = 0 then none else some (s.orderEmbOfFin rfl ⟨m-1,by omega⟩)
def atRank (m : ℕ) : Option α :=
  if h : m < s.card then some (s.orderEmbOfFin rfl ⟨m,h⟩) else none

theorem prior_iff (m : ℕ) (h : m ≤ s.card) (i : Fin s.card) :
    past (prior s m h) (s.orderEmbOfFin rfl i) ↔ m ≤ i.val := by
  unfold prior
  split
  · simp [past, *]
  simp only [past,OrderEmbedding.lt_iff_lt,Fin.lt_def]
  omega

theorem ranked {f : Option α → Option α} (g : ∀ q, Correct (· ∈ s) q (f q))
    (m : ℕ) (h : m ≤ s.card) : f (prior s m h) = atRank s m := by
  have a := g (prior s m h)
  cases e : f (prior s m h) with
  | none =>
    rw [e] at a
    unfold atRank
    split
    · rename_i p
      exact (a _ (s.orderEmbOfFin_mem rfl ⟨m,p⟩) ((prior_iff s m h _).mpr le_rfl)).elim
    rfl
  | some x =>
    rw [e] at a
    obtain ⟨j,rfl⟩ := (show x ∈ Set.range (s.orderEmbOfFin rfl) by
      rw [s.range_orderEmbOfFin]; exact a.1)
    have l := (prior_iff s m h j).mp a.2.1
    have p := l.trans_lt j.isLt
    have r := a.2.2 _ (s.orderEmbOfFin_mem rfl ⟨m,p⟩) ((prior_iff s m h _).mpr le_rfl)
    have w : j = ⟨m,p⟩ := Fin.ext (le_antisymm
      ((s.orderEmbOfFin rfl).le_iff_le.mp r) l)
    rw [w,atRank,dif_pos p]

theorem passes (i : Fin s.card) : prior s (i.val+1) i.isLt = atRank s i.val := by
  simp [prior,atRank,i.isLt]

def sortedBlocks (L : Finset Block) := L.image pack
def visit (L : Finset Block) (i : Fin (sortedBlocks L).card) : Block :=
  unpack ((sortedBlocks L).orderEmbOfFin rfl i)

theorem visit_mono (L : Finset Block) : StrictMono (pack ∘ visit L) :=
  ((sortedBlocks L).orderEmbOfFin rfl).strictMono
theorem visit_inj (L : Finset Block) : Function.Injective (visit L) :=
  fun _ _ e => (visit_mono L).injective (congrArg pack e)
theorem visit_all (L : Finset Block) (u : Block) : u ∈ L ↔ ∃ i, visit L i = u := by
  constructor
  · intro m
    obtain ⟨i,e⟩ := (show pack u ∈ Set.range ((sortedBlocks L).orderEmbOfFin rfl) by
      rw [range_orderEmbOfFin]; exact mem_image_of_mem _ m)
    exact ⟨i,(congrArg unpack e).trans (unpack_pack _)⟩
  rintro ⟨i,rfl⟩
  unfold visit
  obtain ⟨x,m,e⟩ := mem_image.mp ((sortedBlocks L).orderEmbOfFin_mem rfl i)
  rwa [← e,unpack_pack]
end Cursor

end SmallCover.Draft.Clip
