import SmallCover.Draft.CapGraph

/-! The least vertex of a coplanar component is independent of its triangulation. Equality of keys identifies equal components on opposite sides. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
variable {V W : Surface} {p : Blade} {A : Finset Facet} {f g : Facet}
def coordSet (f : Facet) : Finset Space := {f.1,f.2.1,f.2.2}
def posts (A : Finset Facet) (f : Facet) :=
  insert f.1 ((cluster A f).biUnion coordSet)
def tagMin (A : Finset Facet) (f : Facet) : Key :=
  (posts A f).inf' (Finset.insert_nonempty _ _) coordKey

theorem coord_mem {x : Space} : x ∈ coordSet f ↔ x ∈ corners f := by simp [coordSet,corners]
theorem key_convex (v : Key) : Convex ℝ {x | v ≤ coordKey x} := by
  intro x hx y hy i j h k e
  have eq : i • x + j • y = blend x y j := by
    funext l
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,blend,show i = 1-j by linarith]
  rw [eq]
  exact blend_min hx hy ⟨k,by linarith⟩

theorem tagMin_spec (m : f ∈ A) : Minimum (unionPanels (cluster A f)) (tagMin A f) := by
  rw [Minimum,(faces_closed _).closure_eq]
  constructor
  · obtain ⟨x,hx,h⟩ := Finset.exists_mem_eq_inf' (s:=posts A f) (Finset.insert_nonempty _ _) coordKey
    refine ⟨x,?_,h.symm⟩
    rcases Finset.mem_insert.mp hx with rfl|g
    · exact panels_mem (root_mem m) (panel_corner _)
    obtain ⟨u,l,t⟩ := Finset.mem_biUnion.mp g
    exact panels_mem l (subset_convexHull ℝ _ (coord_mem.mp t))
  intro x hx
  obtain ⟨u,l,t⟩ := mem_iUnion₂.mp hx
  have sub : corners u ⊆ {y | tagMin A f ≤ coordKey y} := by
    intro y g
    have m' : y ∈ posts A f :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨u,l,coord_mem.mpr g⟩)
    change tagMin A f ≤ coordKey y
    exact Finset.inf'_le coordKey m'
  exact convexHull_min sub (key_convex _) t

theorem group_eq (ev : Embedded V) (ew : Embedded W)
    (eq : unionPanels (flats V p) = unionPanels (flats W p)) (l : f ∈ flats V p)
    (r : g ∈ flats W p)
    (touch : (unionPanels (cluster (flats V p) f) ∩ unionPanels (cluster (flats W p) g)).Nonempty) :
    unionPanels (cluster (flats V p) f) = unionPanels (cluster (flats W p) g) :=
  Subset.antisymm (cluster_max ew (cluster_connected l) ((cluster_sub _ _).trans eq.subset) touch)
    (cluster_max ev (cluster_connected r) ((cluster_sub _ _).trans eq.symm.subset) (by rw [inter_comm]; exact touch))

theorem same_key (ev : Embedded V) (ew : Embedded W)
    (eq : unionPanels (flats V p) = unionPanels (flats W p)) (l : f ∈ flats V p)
    (r : g ∈ flats W p) (same : tagMin (flats V p) f = tagMin (flats W p) g) :
    unionPanels (cluster (flats V p) f) = unionPanels (cluster (flats W p) g) := by
  have a := (tagMin_spec l).1
  have b := (tagMin_spec r).1
  rw [(faces_closed _).closure_eq] at a b
  obtain ⟨x,hx,u⟩ := a
  obtain ⟨y,hy,v⟩ := b
  have k := coord_inj (u.trans (same.trans v.symm))
  subst y
  exact group_eq ev ew eq l r ⟨_,hx,hy⟩

theorem has_match (ev : Embedded V) (ew : Embedded W)
    (eq : unionPanels (flats V p) = unionPanels (flats W p)) (l : f ∈ flats V p) :
    ∃ g ∈ flats W p, tagMin (flats V p) f = tagMin (flats W p) g := by
  obtain ⟨g,m,a⟩ := mem_iUnion₂.mp (eq.subset (panels_mem l (panel_corner _)))
  have t := group_eq ev ew eq l m
    ⟨_,panels_mem (root_mem l) (panel_corner _),panels_mem (root_mem m) a⟩
  exact ⟨g,m,min_unique (t ▸ tagMin_spec l : Minimum (unionPanels (cluster (flats W p) g)) _) (tagMin_spec m)⟩

end SmallCover.Draft.Clip.Position
