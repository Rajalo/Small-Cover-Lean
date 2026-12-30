import SmallCover.Draft.PanelWalk

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace Walk
open Lattice

variable {J : Type} (l : List J) (a : J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)

def witness (σ : Word l.length) : Sample :=
  rationalSignPoint (fun i : Fin l.length => A (l.getD i a))
    (fun i : Fin l.length => b (l.getD i a)) σ

def items : List Sample := (order (test l a A b) l.length).map (witness l a A b)

def lookup (j : ℕ) : ℕ × Option Sample :=
  feed (test l a A b) l.length (fun p σ => mark j p (witness l a A b σ)) (0,none)

theorem access (j) :
    lookup l a A b j = ((items l a A b).length,(items l a A b)[j]?) := by
  rw [lookup,scan,← List.foldl_map]
  change (items l a A b).foldl (mark j) (0,none) = _
  simpa using seek (items l a A b) 0 j none

theorem range_eq : (items l a A b).toFinset = listedArrangementPoints l a A b := by
  ext q
  simp only [items,List.mem_toFinset,List.mem_map,listedArrangementPoints,rationalArrangementPoints,
    rationalArrangementLabels,Finset.mem_image]
  change _ ↔ ∃ σ ∈ incrementalLabels (test l a A b) l.length, witness l a A b σ = q
  rw [← exact_order]
  simp

theorem once : (items l a A b).Nodup := by
  apply List.Nodup.map_on _ (distinct _ _)
  have h (σ) (m : σ ∈ order (test l a A b) l.length) :
      rationalLabelAt (fun j : Fin l.length => A (l.getD j a))
        (fun j : Fin l.length => b (l.getD j a)) (witness l a A b σ) = σ := by
    apply rationalSignPoint_label
    have mm := List.mem_toFinset.mpr m
    rw [exact_order] at mm
    exact rationalArrangementLabels_feasible (fun j => A (l.getD j a)) (fun j => b (l.getD j a)) _ _ mm
  intro σ m τ n g
  exact (h σ m).symm.trans ((congrArg _ g).trans (h τ n))

theorem count : (items l a A b).length ≤ 4*(2*l.length+1)^3 := by
  rw [← List.toFinset_card_of_nodup (once l a A b),range_eq]
  exact listedArrangementPoints_card l a A b (rationalSpatialForms A)
    (fun i k => congrFun (congrFun (rationalSpatialForms_matrix _) i) k)

/-- At most three signs are waiting at each level. An extension
shares its parent word, and the child cursor is one more digit. -/
def path : ℕ → ℕ
  | 0 => 1
  | n+1 => path n + 4

theorem memory (m : ℕ) : path m = 4*m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [path,ih];omega

theorem schedule :
    probe l a A b ≤ Lattice.visits l.length ∧ path l.length = 4*l.length+1 :=
  ⟨probe_bound _ _ _ _ (rationalSpatialForms A)
    (fun i k => congrFun (congrFun (rationalSpatialForms_matrix _) i) k), memory _⟩

end Walk

namespace Table
variable {J : Type} [Fintype J] (T : Table J)

abbrev seq := Walk.items list T.fallback (A T.row) (rhs T.row)
abbrev Idx := Fin T.seq.length
def atIndex (i : T.Idx) : T.Node :=
  ⟨T.seq.get i, by
    change _ ∈ listedArrangementPoints list T.fallback (A T.row) (rhs T.row)
    rw [← Walk.range_eq,List.mem_toFinset]
    exact List.get_mem _ _⟩

theorem at_bijective : Function.Bijective T.atIndex := by
  constructor
  · intro i j e
    exact (List.nodup_iff_injective_get.mp (Walk.once _ _ _ _)) (congrArg Subtype.val e)
  intro j
  have m := j.property
  change _ ∈ listedArrangementPoints list T.fallback (A T.row) (rhs T.row) at m
  rw [← Walk.range_eq,List.mem_toFinset] at m
  obtain ⟨i,h⟩ := List.get_of_mem m
  exact ⟨i,Subtype.ext h⟩

theorem at_access (i : T.Idx) :
    Walk.lookup list T.fallback (A T.row) (rhs T.row) i =
      (T.seq.length,some (T.atIndex i).val) := by
  rw [Walk.access,List.getElem?_eq_getElem i.isLt]
  rfl

theorem length : T.seq.length ≤ 4*(2*Fintype.card J+1)^3 := by
  simpa [list] using Walk.count list T.fallback (A T.row) (rhs T.row)

end Table
end SmallCover.Draft.Panels
