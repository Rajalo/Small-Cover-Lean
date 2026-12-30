import SmallCover.Draft.RimFrontier

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {u v w : Addr} {g : ℤ → ℤ → Bool}

variable {C : ℤ}

structure Grid (F : List Rect) (C : ℤ) : Prop where
  pos : positive (entries F)
  sep : noOpposite (entries F)
  size : ∀ e ∈ F, withinBox e (squareHull C)

def nodes (F : List Rect) (C : ℤ) : Finset Addr :=
  ((Finset.Icc (-C) C) ×ˢ (Finset.Icc (-C) C)).filter
    (fun u => links (filled F) u ≠ [])

def follow (g : ℤ → ℤ → Bool) (u : Addr) : Addr := (links g u).headD u

theorem follow_arc (h : links g u ≠ []) : arc g u (follow g u) := by
  unfold arc follow
  cases eq : links g u with
  | nil => contradiction
  | cons a l => exact List.mem_cons_self

theorem node_limit : (nodes F C).card ≤ (C+1-(-C)).toNat^2 := by
  unfold nodes
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Int.card_Icc,pow_two]

theorem bounds (A : Grid F C) (h : links (filled F) u ≠ []) :
    -C ≤ u.1 ∧ u.1 ≤ C ∧ -C ≤ u.2 ∧ u.2 ≤ C := by
  have m := on_rim A.pos (follow_arc h) (side_left ..)
  have cl : IsClosed (region F) := (compact_material (List.finite_toSet F)).isClosed
  obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp (show realPt u ∈ region F from cl.closure_eq ▸ m.1)
  have b := within_subset (A.size e he) hp
  simp only [box,squareHull,realPt,mem_prod,mem_Icc,Int.cast_le] at b
  exact ⟨b.1.1,b.1.2,b.2⟩

theorem vertex (A : Grid F C) : u ∈ nodes F C ↔ links (filled F) u ≠ [] := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => ?_⟩
  obtain ⟨a,b,c,d⟩ := bounds A h
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨a,b⟩,Finset.mem_Icc.mpr ⟨c,d⟩⟩,h⟩

abbrev Point (F : List Rect) (C : ℤ) := ↥(nodes F C)

def advance (A : Grid F C) (x : Point F C) : Point F C :=
  ⟨follow (filled F) x,(vertex A).mpr (target (no_branch A.sep)
    (follow_arc ((vertex A).mp x.property)))⟩

def retreat (A : Grid F C) (x : Point F C) : Point F C :=
  let h := no_branch A.sep
  ⟨follow (reverse (filled F)) x,(vertex A).mpr
    (source (reverse_arc.mp (follow_arc (mt (active h _).mp ((vertex A).mp x.property)))))⟩

theorem go (A : Grid F C) (x : Point F C) : arc (filled F) x (advance A x) :=
  follow_arc ((vertex A).mp x.property)

theorem back (A : Grid F C) (x : Point F C) : arc (filled F) (retreat A x) x :=
  reverse_arc.mp (follow_arc (mt (active (no_branch A.sep) _).mp ((vertex A).mp x.property)))

/-- Cyclic successor representation. Evaluation uses just the four cell
labels at the current lattice vertex. -/
def cycles (A : Grid F C) : Equiv.Perm (Point F C) where
  toFun := advance A
  invFun := retreat A
  left_inv x := Subtype.ext (unique (no_branch A.sep).reverseOk
    (flip (back A (advance A x))) (flip (go A x)))
  right_inv x := Subtype.ext (unique (no_branch A.sep) (go A (retreat A x)) (back A x))

def edge (A : Grid F C) (x : Point F C) := side x (cycles A x)

theorem read_grid (A : Grid F C) : frontier (region F) = ⋃ x, edge A x := by
  ext z
  rw [mem_iUnion,exact_rim A.pos]
  constructor
  · rintro ⟨u,v,h,y⟩
    let x : Point F C := ⟨u,(vertex A).mpr (source h)⟩
    have e : v = (cycles A x).val := unique (no_branch A.sep) h (go A x)
    rw [e] at y
    exact ⟨x,y⟩
  rintro ⟨x,h⟩
  exact ⟨x,cycles A x,go A x,h⟩

end SmallCover.Draft.Mesh.Rim

