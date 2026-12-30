import SmallCover.Draft.MeshShift
import SmallCover.Draft.Bisect

/-! A criterion on a single plane. Away from trivial splits the plane normal must be independent of the supporting normals of the local boundary. There is no restriction on diagonals inside a planar panel. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set Filter Topology
namespace Position
variable {M : Set Space} {x : Space} {p : Blade}

def unitNormal (j : Fin 3) : Space := fun i => if j = i then 1 else 0
def eval (n x : Space) := ∑ j, n j * x j
def germ (M : Set Space) (x : Space) (L : Set Space) :=
  L.Finite ∧ (∀ n ∈ L, n ≠ 0) ∧
  ∀ᶠ y in 𝓝 x, y ∈ frontier M → ∃ n ∈ L, eval n y = eval n x
def ordinary (M : Set Space) (p : Blade) :=
  (∃ u, M ⊆ half p u) ∨ ∀ x ∈ plane p,
    ∃ L, germ M x L ∧ unitNormal p.1 ∉ Submodule.span ℝ L
def free (M : Set Space) (x : Space) : Set (Fin 3) :=
  {j | ∃ k : ℤ, x j = k ∧ ∀ u, ¬M ⊆ half (j,k) u}
def position (M : Set Space) := ∀ x,
  ∃ L, germ M x L ∧ ∀ n ∈ Submodule.span ℝ L, supported (free M x) n → n = 0

theorem unit_val (i) (x) : eval (unitNormal i) x = x i := by
  simp [unitNormal,eval,ite_mul]
theorem unit_ne (i) : unitNormal i ≠ 0 := by
  intro h
  have := congrFun h i
  simp [unitNormal] at this

theorem admissible (ok : position M) (p : Blade) : ordinary M p := by
  by_cases e : ∃ u, M ⊆ half p u
  · exact Or.inl e
  right
  intro x hx
  obtain ⟨L,g,a⟩ := ok x
  have d : p.1 ∈ free M x := ⟨p.2,hx,not_exists.mp e⟩
  refine ⟨L,g,fun m => unit_ne _ (a _ m ?_)⟩
  intro j n
  simp [unitNormal,show p.1 ≠ j from fun r => n (r ▸ d)]

theorem free_sub (x) (p) (u) : free (M ∩ half p u) x ⊆ free M x := by
  rintro j ⟨k,r,h⟩
  exact ⟨k,r,fun w a => h w fun _ t => a t.1⟩

theorem locked (e : x ∈ plane p) (u) : p.1 ∉ free (M ∩ half p u) x := by
  rintro ⟨k,g,a⟩
  have d : k = p.2 := by exact_mod_cast (g.symm.trans e : (k:ℝ) = (p.2:ℝ))
  subst k
  exact a u inter_subset_right

theorem rim (p) (u) : frontier (half p u) ⊆ plane p := by
  cases u with
  | false => exact frontier_lt_subset_eq (continuous_apply _) continuous_const
  | true =>
    intro x m
    exact Eq.symm (frontier_lt_subset_eq (f:=fun _ : Space => (p.2:ℝ))
      (g:=fun y => y p.1) continuous_const (continuous_apply _) m)

theorem blank : position ∅ := by
  intro x
  refine ⟨∅,⟨finite_empty,by simp,by simp⟩,?_⟩
  simp

theorem simple_case (s : Bool) (a : M ⊆ half p s) (g : position M) (u) :
    position (M ∩ half p u) := by
  by_cases e : s = u
  · subst u; rwa [inter_eq_left.mpr a]
  have t : M ∩ half p u = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro x ⟨m,l⟩
    change False
    have k := a m
    cases s <;> cases u <;> simp [half] at k l e <;> linarith
  rw [t]; exact blank
end Position

end SmallCover.Draft.Clip
