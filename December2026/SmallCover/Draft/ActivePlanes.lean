import SmallCover.Draft.FacePlanes

/-! Use the simplicial-complex convention on the input. At a point on several triangles, a minimal incident face is a common face of every incident triangle. The grid test needs just that face. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Events Set Filter Topology
namespace Position
abbrev FaceId (n : ℕ) := Fin n × (Fin 3 → Fin 3)
variable {n : ℕ} {U : Set Space} {M : Fin n → Triple}
def allFaces (M : Fin n → Triple) (f : FaceId n) := M f.1 ∘ f.2
def topFace (i : Fin n) : FaceId n := (i,id)
def offset (M : Fin n → Triple) := shift3 (meshRadix (allFaces M))
def move (M : Fin n → Triple) (U : Set Space) := (Homeomorph.addRight (offset M)) ⁻¹' U

/-- The nonempty intersection axiom for a simplicial boundary. Lower-dimensional
faces are represented using repeated vertices. U denotes the open material. -/
structure Simplicial (M : Fin n → Triple) (U : Set Space) : Prop where
  front : ∀ x, x ∈ frontier U ↔ ∃ i, x ∈ simplex (M i)
  proper : ∀ i, ∃ j, faceNormal (tripleFrame (M i)) j ≠ 0
  shared : ∀ x i j, x ∈ simplex (allFaces M i) → x ∈ simplex (allFaces M j) →
    ∃ k, x ∈ simplex (allFaces M k) ∧ vertices (allFaces M k) ⊆ vertices (allFaces M i) ∧
      vertices (allFaces M k) ⊆ vertices (allFaces M j)

variable (S : Simplicial M U)
include S in
theorem smallest {x : Space} (m : x ∈ frontier U) :
    ∃ f, x ∈ simplex (allFaces M f) ∧
      ∀ i, x ∈ simplex (M i) → vertices (allFaces M f) ⊆ vertices (M i) := by
  let F := Finset.univ.filter fun i => x ∈ simplex (allFaces M i)
  obtain ⟨i,a⟩ := (S.front x).mp m
  have ne : F.Nonempty := ⟨topFace i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩⟩
  obtain ⟨f,h,g⟩ := Finset.exists_min_image F (fun t => (vertices (allFaces M t)).card) ne
  have w := (Finset.mem_filter.mp h).2
  refine ⟨f,w,?_⟩
  intro j t
  obtain ⟨k,l,r,b⟩ := S.shared x f (topFace j) w t
  have e := Finset.eq_of_subset_of_card_le r (g k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,l⟩))
  rw [← e]
  exact b

def localPlanes (M : Fin n → Triple) (x : Space) :=
  (fun i => normal (M i)) '' {i | x + offset M ∈ simplex (M i)}
theorem translates (a n y x : Space) (e : eval n (y+a) = eval n (x+a)) :
    eval n y = eval n x := by
  simpa [eval,mul_add,Finset.sum_add_distrib] using e

include S in
theorem plane_germ (x) : germ (move M U) x (localPlanes M x) := by
  refine ⟨(Set.toFinite _).image _,?_,?_⟩
  · rintro _ ⟨i,_,rfl⟩ e
    obtain ⟨j,h⟩ := S.proper i
    have r := congrFun e j
    exact h (by exact_mod_cast (show (faceNormal (tripleFrame (M i)) j:ℝ) = 0 from r))
  have near : ∀ᶠ y in 𝓝 x, ∀ i, y + offset M ∈ simplex (M i) → x + offset M ∈ simplex (M i) := by
    apply eventually_all.mpr
    intro i
    by_cases m : x + offset M ∈ simplex (M i)
    · exact Eventually.of_forall fun _ _ => m
    have o := (triangle_closed (M i)).isOpen_compl.preimage (Homeomorph.addRight (offset M)).continuous
    filter_upwards [o.mem_nhds (x:=x) m] with y hy a
    exact (hy a).elim
  filter_upwards [near] with y r hy
  rw [move,← Homeomorph.preimage_frontier] at hy
  obtain ⟨i,a⟩ := (S.front (y+offset M)).mp hy
  exact ⟨_,⟨i,r i a,rfl⟩,translates _ _ _ _
    ((at_point (plane_aligned _) a).trans (at_point (plane_aligned _) (r i a)).symm)⟩
end Position

end SmallCover.Draft.Clip
