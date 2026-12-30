import SmallCover.Draft.TileAxes

/-! The charged minimum uses a fixed traversal of all shift pairs, with an explicit tie rule. Each output index keeps both the district and the record, so equal physical jobs still count separately. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
variable {M q : ℕ} {W : Type} {X : Set (Pt 2)}
def shifts (M : ℕ) : List (Shift M) :=
  (List.finRange M).flatMap fun u => (List.finRange M).map fun v => (u,v)

theorem shifts_length (M : ℕ) : (shifts M).length = M^2 := by
  simp [shifts,List.length_flatMap,sq]

theorem shifts_all (s : Shift M) : s ∈ shifts M := by
  exact List.mem_flatMap.mpr ⟨s.1,List.mem_finRange _,List.mem_map.mpr
    ⟨s.2,List.mem_finRange _,rfl⟩⟩

def cheaper (cost : Shift M → ℕ) (u v : Shift M) := if cost u ≤ cost v then u else v
def purchase (m : 0 < M) (cost : Shift M → ℕ) :=
  (shifts M).foldr (cheaper cost) (⟨0,m⟩,⟨0,m⟩)

theorem purchase_best (m : 0 < M) (cost : Shift M → ℕ) (s : Shift M) :
    cost (purchase m cost) ≤ cost s := by
  have h (L : List (Shift M)) (hs : s ∈ L) :
      cost (L.foldr (cheaper cost) (⟨0,m⟩,⟨0,m⟩)) ≤ cost s := by
    induction L with
    | nil => simp at hs
    | cons t L ih =>
      rw [List.foldr_cons,cheaper]
      rcases List.mem_cons.mp hs with rfl|e
      · split <;> omega
      have w := ih e
      split <;> omega
  exact h _ (shifts_all s)

abbrev At (W : Type) := Σ _ : Tile, W
def printed (D : Finset Tile) (rows : Tile → Finset W) : Finset (At W) := D.sigma rows
theorem printed_card (D : Finset Tile) (rows : Tile → Finset W) :
    (printed D rows).card = ∑ t ∈ D, (rows t).card := Finset.card_sigma _ _

def sound (X : Set (Pt 2)) (qual : Set (Pt 2) → Prop) (out : Finset (At W))
    (get : At W → Set (Pt 2)) :=
  (∀ j ∈ out, qual (get j)) ∧ (⋃ j ∈ out, get j) = X

theorem assemble {s : Shift M} {D : Finset Tile} {R : Tile → Finset W}
    {qual : Set (Pt 2) → Prop} {get : At W → Set (Pt 2)}
    (reg : closure (interior X) = X)
    (bounded : ∀ t, (interior X ∩ within s t).Nonempty → t ∈ D)
    (valid : ∀ t ∈ D, ∀ w ∈ R t, qual (get ⟨t,w⟩) ∧ IsClosed (get ⟨t,w⟩) ∧ get ⟨t,w⟩ ⊆ X)
    (localCov : ∀ t ∈ D, ∀ x ∈ interior X ∩ within s t, ∃ w ∈ R t, x ∈ get ⟨t,w⟩) :
    sound X qual (printed D R) get := by
  have g (j) (hj : j ∈ printed D R) := valid j.1 (Finset.mem_sigma.mp hj).1
    j.2 (Finset.mem_sigma.mp hj).2
  refine ⟨fun j h => (g j h).1,Subset.antisymm (iUnion₂_subset fun j h => (g j h).2.2) ?_⟩
  have cl := isClosed_biUnion_finset (s:=printed D R) fun j h => (g j h).2.1
  conv_lhs => rw [← reg]
  apply closure_minimal _ cl
  refine (dense_off.open_subset_closure_inter isOpen_interior).trans (closure_minimal ?_ cl)
  rintro x ⟨hx,ho⟩
  obtain ⟨t,m⟩ := tile_of_off s ho
  have e := bounded t ⟨x,hx,m⟩
  obtain ⟨w,v,b⟩ := localCov t e x ⟨hx,m⟩
  exact mem_iUnion₂.mpr ⟨⟨t,w⟩,Finset.mem_sigma.mpr ⟨e,v⟩,b⟩

end SmallCover.Draft.Scheme
