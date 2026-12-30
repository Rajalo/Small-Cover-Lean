import SmallCover.Geometry

/-!
# Charging and gluing local covers

These statements separate the geometry (which cells a piece meets) from the
finite double-counting argument. `at_most_27_grid_cells` supplies the geometric
input whenever `touches` records intersections with integer unit cells.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

theorem sum_local_budgets {Cell Piece : Type*} [Fintype Cell] [DecidableEq Piece]
    (O : Finset Piece) (touches : Piece → Cell → Prop) (k : Cell → ℕ)
    (hlocal : ∀ d, k d ≤ (O.filter (fun f => touches f d)).card)
    (htouch : ∀ f ∈ O, (Finset.univ.filter (touches f)).card ≤ 27) :
    (∑ d, k d) ≤ 27 * O.card := by
  calc
    (∑ d, k d) ≤ ∑ d, (O.filter (fun f => touches f d)).card :=
      Finset.sum_le_sum fun d _ => hlocal d
    _ = ∑ f ∈ O, (Finset.univ.filter (touches f)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    _ ≤ ∑ _f ∈ O, 27 := Finset.sum_le_sum fun f hf => htouch f hf
    _ = 27 * O.card := by simp [Nat.mul_comm]

def unionCover {Cell Candidate : Type*} [Fintype Cell] [DecidableEq Candidate]
    (S : Cell → Finset Candidate) : Finset Candidate := Finset.univ.biUnion S

theorem unionCover_covers {Cell Point Candidate : Type*}
    [Fintype Cell] [Fintype Candidate] [DecidableEq Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (localDemand : Cell → Set Point)
    (S : Cell → Finset Candidate)
    (hregions : ∀ x ∈ demand, ∃ d, x ∈ localDemand d)
    (hcovers : ∀ d, Covers hit (localDemand d) (S d)) :
    Covers hit demand (unionCover S) := by
  intro x hx
  obtain ⟨d, hd⟩ := hregions x hx
  obtain ⟨f, hf, hh⟩ := hcovers d x hd
  exact ⟨f, Finset.mem_biUnion.mpr ⟨d, Finset.mem_univ _, hf⟩, hh⟩

theorem unionCover_card_le {Cell Candidate : Type*}
    [Fintype Cell] [DecidableEq Candidate] (S : Cell → Finset Candidate) :
    (unionCover S).card ≤ ∑ d, (S d).card := Finset.card_biUnion_le

end SmallCover
