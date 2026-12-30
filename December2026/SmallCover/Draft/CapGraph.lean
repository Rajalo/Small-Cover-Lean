import SmallCover.Draft.CapRegion

/-! Connected groups of coplanar triangles are computed using only shared vertex coordinates. A tag posting list for a single vertex can be joined as a star. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Relation
variable {V : Surface} {p : Blade} {A : Finset Facet} {f g : Facet}

def hop (A : Finset Facet) (f g : Facet) := g ∈ A ∧ (corners f ∩ corners g).Nonempty
def cluster (A : Finset Facet) (f : Facet) := A.filter (ReflTransGen (hop A) f)
theorem root_mem (m : f ∈ A) : f ∈ cluster A f := Finset.mem_filter.mpr ⟨m,ReflTransGen.refl⟩
theorem panel_corner (f : Facet) : f.1 ∈ panel f :=
  subset_convexHull ℝ _ (by simp [corners])
theorem panels_touch (ev : Embedded V) (a : f ∈ flats V p) (b : g ∈ flats V p)
    (meet : (panel f ∩ panel g).Nonempty) : (corners f ∩ corners g).Nonempty := by
  by_cases h : f = g
  · exact ⟨f.1,by simp [corners,h]⟩
  have e := ev.shared.forall (fun i j k => ⟨k.1.symm,by rw [inter_comm,k.2,inter_comm]⟩)
    (flat_iff.mp a).1 (flat_iff.mp b).1 h
  by_contra no
  rw [e.2,not_nonempty_iff_eq_empty.mp no,convexHull_empty] at meet
  exact not_nonempty_empty meet

theorem panels_mem (ha : f ∈ A) : panel f ⊆ unionPanels A :=
  fun _ h => mem_iUnion₂.mpr ⟨f,ha,h⟩
theorem cluster_sub (A : Finset Facet) (f) : unionPanels (cluster A f) ⊆ unionPanels A :=
  iUnion₂_subset fun _ m => panels_mem (Finset.mem_filter.mp m).1
theorem cluster_connected (m : f ∈ A) : IsPreconnected (unionPanels (cluster A f)) := by
  let S := unionPanels (cluster A f)
  have reach (k) (r : ReflTransGen (hop A) f k) :
      k ∈ A ∧ panel k ⊆ connectedComponentIn S f.1 := by
    induction r with
    | refl => exact ⟨m,(convex_convexHull ℝ (corners f)).isPreconnected.subset_connectedComponentIn
        (panel_corner _) (panels_mem (root_mem m))⟩
    | @tail i j r edge ih =>
      obtain ⟨x,hi,hj⟩ := edge.2
      have ex : x ∈ connectedComponentIn S f.1 := ih.2 (subset_convexHull ℝ _ hi)
      refine ⟨edge.1,?_⟩
      rw [connectedComponentIn_eq ex]
      have w : j ∈ cluster A f := Finset.mem_filter.mpr ⟨edge.1,r.tail edge⟩
      exact (convex_convexHull ℝ (corners j)).isPreconnected.subset_connectedComponentIn
        (subset_convexHull ℝ _ hj) (panels_mem w)
  have eq : S = connectedComponentIn S f.1 := Subset.antisymm
    (iUnion₂_subset fun k h => (reach k (Finset.mem_filter.mp h).2).2)
    (connectedComponentIn_subset _ _)
  change IsPreconnected S
  rw [eq]
  exact isPreconnected_connectedComponentIn

theorem cluster_max (ev : Embedded V) {S : Set Space} (pc : IsPreconnected S)
    (sub : S ⊆ unionPanels (flats V p)) (meet : (S ∩ unionPanels (cluster (flats V p) f)).Nonempty) :
    S ⊆ unionPanels (cluster (flats V p) f) := by
  let A := flats V p
  let B := cluster A f
  let C := A \ B
  have all : S ⊆ unionPanels B ∪ unionPanels C := by
    intro y m
    obtain ⟨k,h,g⟩ := mem_iUnion₂.mp (sub m)
    by_cases l : k ∈ B
    · exact Or.inl (panels_mem l g)
    exact Or.inr (panels_mem (Finset.mem_sdiff.mpr ⟨h,l⟩) g)
  intro y m
  by_contra neg
  obtain ⟨x,_,a,b⟩ := isPreconnected_closed_iff.mp pc _ _ (faces_closed B)
    (faces_closed C) all meet ⟨y,m,(all m).resolve_left neg⟩
  obtain ⟨i,l,hi⟩ := mem_iUnion₂.mp a
  obtain ⟨j,r,hj⟩ := mem_iUnion₂.mp b
  obtain ⟨li,t⟩ := Finset.mem_filter.mp l
  obtain ⟨rj,no⟩ := Finset.mem_sdiff.mp r
  exact no (Finset.mem_filter.mpr ⟨rj,t.tail ⟨rj,panels_touch ev li rj ⟨_,hi,hj⟩⟩⟩)

end SmallCover.Draft.Clip.Position
