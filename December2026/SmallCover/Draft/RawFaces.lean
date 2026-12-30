import SmallCover.Draft.SingleSlice
import SmallCover.Draft.FanHull

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

def flat (M : Set Space) := ∀ x ∈ frontier M, ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
  ∃ h : U ≃ₜ V, ∀ y : U, y.val ∈ M ↔ (h y).val 0 < 0
def meets (f g : Facet) := panel f ≠ panel g ∧
  panel f ∩ panel g = convexHull ℝ (corners f ∩ corners g)
def outside (M : Set Space) (f : Facet) :=
  ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c = 1 →
    ∀ᶠ y in 𝓝 (a • f.1 + b • f.2.1 + c • f.2.2),
      y ∈ M ↔ Stars.vol f.1 f.2.1 f.2.2 y < 0

/-- Unordered outward triangles. No grouping of the boundary, auxiliary
points, connected sides, volume data or collar data form part of the list. -/
structure Sheet (M : Set Space) (L : List Facet) : Prop where
  op : IsOpen M
  compact : IsCompact (closure M)
  solid : interior (closure M) = M
  localChart : flat M
  cover : frontier M = ⋃ f ∈ L, panel f
  proper : ∀ f ∈ L, ∃ x, Stars.vol f.1 f.2.1 f.2.2 x ≠ 0
  shared : L.Pairwise meets
  outward : ∀ f ∈ L, outside M f

theorem symm (h : meets f g) : meets g f :=
  ⟨Ne.symm h.1,by rw [inter_comm,h.2,inter_comm]⟩

def tag (M : Set Space) (f : Facet) := connectedComponentIn (frontier M) f.1
def tags (M : Set Space) (L : List Facet) := L.toFinset.image (tag M)
abbrev Id (M : Set Space) (L : List Facet) := Fin (tags M L).card
def key (M : Set Space) (L : List Facet) : Id M L ≃ ↥(tags M L) :=
  (Finset.equivFin (tags M L)).symm
def skin (M : Set Space) (L : List Facet) (i : Id M L) := (key M L i).val
def rows (M : Set Space) (L : List Facet) (i : Id M L) :=
  L.filter fun f => decide (tag M f = skin M L i)
variable {i j : Id M L}

theorem skin_inj (h : skin M L i = skin M L j) : i = j :=
  (key M L).injective (Subtype.ext h)
theorem row : f ∈ rows M L i ↔ f ∈ L ∧ tag M f = skin M L i := by simp [rows]
theorem anchor (i : Id M L) : ∃ f ∈ rows M L i, tag M f = skin M L i := by
  obtain ⟨f,l,a⟩ := Finset.mem_image.mp (key M L i).property
  exact ⟨f,row.mpr ⟨List.mem_toFinset.mp l,a⟩,a⟩
theorem locate (M : Set Space) (m : f ∈ L) : ∃ i, f ∈ rows M L i := by
  let a : ↥(tags M L) := ⟨tag M f, Finset.mem_image.mpr ⟨_,List.mem_toFinset.mpr m,rfl⟩⟩
  refine ⟨(key M L).symm a,row.mpr ⟨m,?_⟩⟩
  rw [skin,Equiv.apply_symm_apply]

theorem corner (f : Facet) : f.1 ∈ panel f :=
  subset_convexHull ℝ _ (by simp [corners])
variable (S : Sheet M L)
include S
theorem same {x} (m : f ∈ L) (h : x ∈ panel f) :
    x ∈ tag M f ∧ tag M f = connectedComponentIn (frontier M) x := by
  have sub : panel f ⊆ frontier M := by rw [S.cover];exact fun _ t => mem_iUnion₂.mpr ⟨f,m,t⟩
  have a : x ∈ tag M f :=
    (convex_convexHull ℝ (corners f)).isPreconnected.subset_connectedComponentIn (corner _) sub h
  exact ⟨a,connectedComponentIn_eq a⟩

theorem partition (i : Id M L) : skin M L i = ⋃ f ∈ rows M L i, panel f := by
  refine Subset.antisymm ?_ (iUnion₂_subset fun f l x m => ?_)
  · obtain ⟨f,_,h⟩ := anchor i
    intro x a
    rw [← h] at a
    have b := connectedComponentIn_subset _ _ a
    rw [S.cover] at b
    obtain ⟨g,m,n⟩ := mem_iUnion₂.mp b
    exact mem_iUnion₂.mpr ⟨g,row.mpr ⟨m,(same S m n).2.trans
      ((connectedComponentIn_eq a).symm.trans h)⟩,n⟩
  rw [← (row.mp l).2]
  exact (same S (row.mp l).1 m).1

theorem walls : (⋃ i, skin M L i) = frontier M := by
  simp_rw [partition S,S.cover]
  ext x
  simp only [mem_iUnion,exists_prop]
  constructor
  · rintro ⟨i,f,l,h⟩
    exact ⟨f,(row.mp l).1,h⟩
  rintro ⟨f,l,h⟩
  obtain ⟨i,t⟩ := locate M l
  exact ⟨i,f,t,h⟩

omit S in
theorem disjoint (ne : i ≠ j) : Disjoint (skin M L i) (skin M L j) := by
  obtain ⟨f,_,a⟩ := anchor i
  obtain ⟨g,_,b⟩ := anchor j
  rw [← a,← b]
  exact disjoint_left.mpr fun x u v => ne (skin_inj
    (a.symm.trans ((connectedComponentIn_eq u).trans ((connectedComponentIn_eq v).symm.trans b))))

end SmallCover.Draft.Clip.Position.Raw


