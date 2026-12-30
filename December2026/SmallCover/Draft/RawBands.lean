import SmallCover.Draft.RawPanels

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

open Metric
variable {i j : Id M L}
def cell (M : Set Space) (L : List Facet) (i : Id M L) : Set Space :=
  ⋂ j : Id M L, {x | j = i ∨ infDist x (skin M L i) < infDist x (skin M L j)}

theorem open_cell (i : Id M L) : IsOpen (cell M L i) := by
  apply isOpen_iInter_of_finite
  intro j
  by_cases e : j = i
  · simp [e]
  simp only [e,false_or]
  exact isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)

theorem apart (n : i ≠ j) : Disjoint (cell M L i) (cell M L j) := by
  apply disjoint_left.mpr
  intro x h t
  have a := mem_iInter.mp h j
  have b := mem_iInter.mp t i
  exact lt_asymm (Or.resolve_left a n.symm) (Or.resolve_left b n)

variable (S : Sheet M L)
include S
theorem joined (i : Id M L) : IsConnected (skin M L i) := by
  obtain ⟨f,l,h⟩ := anchor i
  rw [← h,tag]
  apply isConnected_connectedComponentIn_iff.mpr
  rw [S.cover]
  exact mem_iUnion₂.mpr ⟨_,(row.mp l).1,corner _⟩

theorem closed (i : Id M L) : IsCompact (skin M L i) := by
  rw [partition S]
  exact (List.finite_toSet _).isCompact_biUnion fun f _ =>
    (show (corners f).Finite from by simp [corners]).isCompact_convexHull

theorem belongs (i : Id M L) : skin M L i ⊆ cell M L i := by
  intro x hx
  refine mem_iInter.mpr fun j => ?_
  by_cases h : j = i
  · exact Or.inl h
  refine Or.inr ?_
  rw [infDist_zero_of_mem hx]
  exact ((closed S j).isClosed.not_mem_iff_infDist_pos (joined S j).nonempty).mp
    (fun t => disjoint_left.mp (disjoint h) t hx)

theorem unique_wall (i : Id M L) : cell M L i ∩ frontier M ⊆ skin M L i := by
  rintro x ⟨m,h⟩
  rw [← walls S] at h
  obtain ⟨j,a⟩ := mem_iUnion.mp h
  by_cases e : i = j
  · rwa [e]
  exact (disjoint_left.mp (apart e) m (belongs S j a)).elim
omit S

/-- Separation into two sides and an arbitrarily narrow bicollar of
a single compact connected locally flat surface. -/
structure Sides (A U : Set Space) where
  inn : Set Space
  out : Set Space
  band : Set Space
  inside : IsOpen inn
  outside : IsOpen out
  apart : Disjoint inn out
  wall : (inn ∪ out)ᶜ = A
  rim : frontier inn = A
  outer : frontier out = A
  bounded : IsCompact (closure inn)
  surrounds : A ⊆ band
  narrow : band ⊆ U
  wide : IsOpen band
  joined : IsConnected band
  twoIn : IsConnected (band ∩ inn)
  twoOut : IsConnected (band ∩ out)

def Separation := ∀ M A U : Set Space, flat M → IsCompact A → IsConnected A →
  IsOpen U → A ⊆ U → U ∩ frontier M = A → Nonempty (Sides A U)

def pair (J : Separation) (S : Sheet M L) (i : Id M L) : Sides (skin M L i) (cell M L i) :=
  (J M _ _ S.localChart (closed S i) (joined S i) (open_cell i) (belongs S i)
    (Subset.antisymm (unique_wall S i)
      (subset_inter (belongs S i) (by rw [← walls S]; exact subset_iUnion _ i)))).some

end SmallCover.Draft.Clip.Position.Raw
