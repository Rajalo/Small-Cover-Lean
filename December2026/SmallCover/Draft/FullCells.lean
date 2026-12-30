import SmallCover.Draft.PlaneSamples

/-! All-dimensional material labels from full-dimensional queries. A point of a face is interior exactly when every incident open chamber is inside. The proof uses closedness and density and also handles unbounded chambers. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Grid.DistrictData Lattice
variable {J : Type} [Fintype J] (V : J → Equation) (r : J) {X : Set XY}

def full (j : Idx V r) := ∀ k, label V r j k ≠ .zero

theorem clear_iff {i : Idx V r} {x} (hx : x ∈ zone V r i) : full V r i ↔
    ∀ k, affineValue (form (V k)) (rhs V k) x ≠ 0 := by
  apply forall_congr'
  intro k
  have e := (AffineSign.holds_iff _ _).mp (hx k)
  rw [← e,ne_eq,ne_eq,← AffineSign.holds_iff]
  rfl

def interiorTest (ok : Idx V r → Bool) (i : Idx V r) :=
  decide (∀ j, leFace V r i j = true → (∀ k, label V r j k ≠ .zero) → ok j = true)

theorem full_iff (live : ∀ j, ∃ v, form (V j) v ≠ 0) (closed : IsClosed X)
    (ok : Idx V r → Bool) (test : ∀ j, full V r j → ∀ x ∈ zone V r j, ok j = true ↔ x ∈ interior X)
    (i : Idx V r) (x) (hx : x ∈ zone V r i) :
    interiorTest V r ok i = true ↔ x ∈ interior X := by
  rw [interiorTest,decide_eq_true_eq]
  constructor
  · intro h
    let A := Finset.univ.filter (fun j => (∀ k, label V r j k ≠ .zero) ∧ ok j ≠ true)
    let F := ⋃ j ∈ A, closure (zone V r j)
    have cl : IsClosed F := isClosed_biUnion_finset fun _ _ => isClosed_closure
    have outside : Xᶜ ⊆ F := by
      intro z hz
      apply cl.closure_eq.subset
      apply mem_closure_iff.mpr
      intro U op m
      obtain ⟨p,⟨a,b⟩,e⟩ := Events.misses_all (form ∘ V) (fun j => (rhs V j:ℝ))
        live Finset.univ (op.inter closed.isOpen_compl) ⟨z,m,hz⟩
      obtain ⟨j,g⟩ := zone_cover V r p
      have l := (clear_iff V r g).mpr fun k => e k (Finset.mem_univ _)
      have no : ok j ≠ true := fun y => b (interior_subset ((test j l _ g).mp y))
      exact ⟨p,a,mem_iUnion₂.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,l,no⟩,subset_closure g⟩⟩
    by_contra neg
    have m : x ∈ closure Xᶜ := by rwa [closure_compl]
    obtain ⟨j,g,z⟩ := mem_iUnion₂.mp (closure_minimal outside cl m)
    have le := (face_iff V r i j).mpr ((system V r).frontier j i ⟨x,hx,z⟩)
    obtain ⟨_,l,no⟩ := Finset.mem_filter.mp g
    exact no (h j le l)
  intro g j le l
  have h := (face_iff V r i j).mp le hx
  obtain ⟨p,a,b⟩ := mem_closure_iff.mp h _ isOpen_interior g
  exact (test j l p b).mpr a

end SmallCover.Draft.OverlayProof
