import SmallCover.Draft.Planar
import SmallCover.RationalFeasibility

/-! The marking step of Lemma 33. A finite union of rational sign cells is tested directly by the executable mixed-inequality solver, including strict cell boundaries. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Finset Sweep
structure Patch (m : ℕ) where
  A : Matrix (Fin m) (Fin 2) ℚ
  b : Fin m → ℚ
  label : Fin m → AffineSign

variable {m : ℕ}
def Patch.inside (p : Patch m) (x : Plane) :=
  ∀ r, (p.label r).holds ((∑ k, (p.A r k:ℝ)*(![x.1,x.2] k)) + p.b r)
def material (P : List (Patch m)) := {x | ∃ p ∈ P, p.inside x}
def lines2 : Fin 4 → Fin 2 → ℚ := ![![1,0],![-1,0],![0,1],![0,-1]]
def bias2 (i j : ℕ) : Fin 4 → ℚ := ![-(i:ℚ),i+1,-(j:ℚ),j+1]
def probe (p : Patch m) (i j : ℕ) :=
  rationalSignFeasible (Sum.elim p.A lines2) (Sum.elim p.b (bias2 i j))
    (Sum.elim p.label (fun _ => .positive))
def bit (P : List (Patch m)) (i j : ℕ) := P.any fun p => probe p i j

theorem cell_lines (x : Fin 2 → ℝ) (i j : ℕ) :
    (∀ r, (0:ℝ) < (∑ k, (lines2 r k:ℝ)*x k) + bias2 i j r) ↔ cell i j (x 0,x 1) := by
  simp [Fin.forall_fin_succ,Fin.sum_univ_succ,lines2,bias2,cell]

theorem probe_correct (p : Patch m) (i j : ℕ) :
    probe p i j = true ↔ ∃ x, p.inside x ∧ cell i j x := by
  rw [probe,rationalSignFeasible_correct]
  constructor
  · rintro ⟨x,h⟩
    refine ⟨(x 0,x 1),?_,(cell_lines x i j).mp (fun r => h (.inr r))⟩
    have eq : ![x 0,x 1] = x := by funext k; fin_cases k <;> rfl
    unfold Patch.inside
    rw [eq]
    exact fun r => h (.inl r)
  · rintro ⟨x,hx,h⟩
    refine ⟨![x.1,x.2],?_⟩
    rintro (r|r)
    · exact hx r
    · exact (cell_lines ![x.1,x.2] i j).mpr h r

theorem mark_correct (P : List (Patch m)) (i j : ℕ) :
    bit P i j = true ↔ marked (material P) i j := by
  simp only [bit,List.any_eq_true,probe_correct,marked,material,Set.mem_setOf_eq]
  constructor
  · rintro ⟨p,hp,x,hx,g⟩
    exact ⟨x,⟨p,hp,hx⟩,g⟩
  · rintro ⟨x,⟨p,hp,hx⟩,g⟩
    exact ⟨p,hp,x,hx,g⟩

theorem marked_row (P : List (Patch m)) (N q j : ℕ) :
    (grid (material P) N q).needs j =
    ((range N).filter fun i => bit P i j = true).image (fun i => choices N q i j) := by
  simp only [grid,mark_correct]

theorem all_placements (P : Set Plane) (N q : ℕ) :
    covers (grid P N q) N univ := by
  intro j hj X hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have lt := mem_range.mp (mem_filter.mp hi).1
  let c : Placement N q := (⟨i,by omega⟩,⟨j,by omega⟩)
  exact ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,⟨le_rfl,Nat.le_add_right _ _⟩,
    ⟨le_rfl,Nat.le_add_right _ _⟩⟩⟩

theorem exact_cost (P : Set Plane) (N q : ℕ) :
    ∃ a ∈ table (grid P N q) N, ∃ S : Finset (Placement N q), S.card = a.2 ∧
      (∀ p ∈ closure (openDemand P N), ∃ c ∈ S, Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p) ∧
      ∀ U : Finset (Placement N q), (∀ p ∈ closure (openDemand P N),
        ∃ c ∈ U, Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p) → S.card ≤ U.card := by
  obtain ⟨_,_,w⟩ := complete _ N _ (all_placements P N q)
  obtain ⟨a,ha,mn⟩ := Finset.exists_min_image (table (grid P N q) N) Prod.snd ⟨_,w⟩
  obtain ⟨S,_,h,_,eq⟩ := sound _ _ _ ha
  refine ⟨a,ha,S,eq.symm,(cover_equivalence _ _ _ _).mp h,?_⟩
  intro U hu
  obtain ⟨_,g,r⟩ := complete _ _ U ((cover_equivalence _ _ _ _).mpr hu)
  exact eq.symm.le.trans ((mn _ r).trans (g.trans (card_filter_le _ _)))

end SmallCover.Draft.Planar
