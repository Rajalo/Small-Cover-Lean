import SmallCover.Draft.PaidSweep
import SmallCover.Draft.TileMarks

/-! Optimality for the actual list selected by the program, including a possibly empty polygon intersection and the district boundary convention. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Finset Sweep Ray
variable {N q : ℕ} {P : Set Plane} {f : Bits}

theorem solution_of_cost (h : correctBits f P) (U : Selection N q)
    (cov : covers (grid P N q) N U) :
    ∃ A ∈ (engine f N q N).val, A.card ≤ U.card := by
  obtain ⟨k,c,t⟩ := complete _ _ U cov
  rw [← (engine_spec h N q N).2] at t
  obtain ⟨A,a,e⟩ := List.mem_map.mp (List.mem_toFinset.mp t)
  have card : A.card = k := congrArg Prod.snd e
  exact ⟨A,a,card.le.trans (c.trans (card_filter_le _ _))⟩

theorem solve_optimal (h : correctBits f P) (N q : ℕ) :
    covers (grid P N q) N (solve f N q).val ∧
    ∀ U, covers (grid P N q) N U → (solve f N q).val.card ≤ U.card := by
  obtain ⟨A,m,_⟩ := solution_of_cost h _ (all_placements P N q)
  cases e : (engine f N q N).val.argmin Finset.card with
  | none =>
    rw [List.argmin_eq_none.mp e] at m
    exact (List.not_mem_nil m).elim
  | some S =>
    obtain ⟨a,b,_⟩ := List.argmin_eq_some_iff.mp e
    simp only [solve,e,Option.getD_some]
    refine ⟨((engine_spec h N q N).1 S a).2,?_⟩
    intro U hu
    obtain ⟨V,g,r⟩ := solution_of_cost h U hu
    exact (b V g).trans r

def serves (P : Set Plane) (A : Selection N q) :=
  ∀ p ∈ closure (interior P ∩ openTile N), ∃ c ∈ A, Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p

theorem serves_iff (P : Set Plane) (A : Selection N q) :
    serves P A ↔ covers (grid (interior P) N q) N A := by
  rw [serves,← tile_closure,cover_equivalence]

variable {n B : ℕ} {E : Fin n → Edge} {a : Origin}
def tileProgram (E : Fin n → Edge) (a : Origin) (B N q : ℕ) : Run (Selection N q) :=
  let init := prepareTile E a B q N
  let t := solve init.val N q
  ⟨t.val,init.work+t.work⟩

theorem tile_optimal (D : Boundary E P) (cross : PolygonParity E P) (he : EdgeHeight E B)
    (ha : originBits a B) (hq : 0 < q) (N : ℕ) :
    serves (localSet a q P) (tileProgram E a B N q).val ∧
    ∀ U : Selection N q, serves (localSet a q P) U →
      (tileProgram E a B N q).val.card ≤ U.card := by
  have r := solve_optimal (prepareTile_spec D cross he ha hq N) N q
  exact ⟨(serves_iff _ _).mpr r.1,fun U u => r.2 U ((serves_iff _ _).mp u)⟩

def sweepWidth (n B N q : ℕ) :=
  2*digits (testWidth (localBits B q+N)) + n + 16*(N+q+1)^2 + 128
def tileTime (n B N q : ℕ) :=
  bitCharge (sweepWidth n B N q) (initialCost n (localBits B q) N+sweepBudget N q)

theorem tile_time (D : Boundary E P) (cross : PolygonParity E P) (he : EdgeHeight E B)
    (ha : originBits a B) (hq : 0 < q) (N : ℕ) :
    bitCharge (sweepWidth n B N q) (tileProgram E a B N q).work ≤ tileTime n B N q :=
  bitCharge_mono le_rfl (Nat.add_le_add (prepareTile_cost he ha q N)
    (solve_cost (prepareTile_spec D cross he ha hq N) _ _))

end SmallCover.Draft.Planar
