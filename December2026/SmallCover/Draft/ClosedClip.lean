import SmallCover.Draft.RawNormals
import SmallCover.Draft.RawListing

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {p : Blade} {u : Bool}
def crossed (L : List Facet) (p : Blade) : ℕ :=
  (L.filter fun f => decide ((panel f ∩ plane p).Nonempty)).length

/-- Exact arithmetic formulation of one-sided clipping and capping.
The input and output are ungrouped triangle lists. Geometry is specified
by the closed solid. Only a locally product cut with material on both
sides reaches the call, and no common cap convention is required. -/
structure ClosedClip where
  c : ℕ
  call : List Facet → Blade → Bool → Answer
  valid : ∀ {P L} (p : Blade) (u : Bool), closure (interior P) = P →
    Sheet (interior P) L →
    (∀ x ∈ plane p ∩ frontier P, productAt (interior P) p x) →
    (interior P ∩ half p u).Nonempty → (interior P ∩ half p (!u)).Nonempty →
    let A := call L p u
    Sheet (interior (P ∩ closure (half p u))) A.triangles ∧
    A.triangles.length ≤ 2^c * L.length ∧
    A.time ≤ 2^c * (L.length + sortCost (crossed L p)) ∧
    A.memory ≤ 2^c * L.length

theorem closed_regular (S : Sheet M L) (a : transverse M p) (u : Bool) :
    closure (interior (closure M ∩ closure (half p u))) = closure M ∩ closure (half p u) := by
  rw [interior_inter,S.solid,regular_half]
  exact exact_closure S.op a u

variable (F : ClosedClip)
theorem clip_solid (S : Sheet M L) (a : transverse M p)
    (b : (M ∩ half p u).Nonempty) (c : (M ∩ half p (!u)).Nonempty) :
    let A := F.call L p u
    Sheet (M ∩ half p u) A.triangles ∧ A.triangles.length ≤ 2^F.c*L.length ∧
      A.time ≤ 2^F.c * (L.length + sortCost (crossed L p)) ∧ A.memory ≤ 2^F.c * L.length := by
  have e : closure (interior (closure M)) = closure M := by rw [S.solid]
  have q := F.valid (P:=closure M) (L:=L) p u e
  rw [interior_inter,S.solid,regular_half] at q
  exact q S (fun _ t => product S a t.1) b c

theorem intersect_cost (L : List Facet) (p : Blade) :
    L.length + sortCost (crossed L p) ≤ 2 * sortCost L.length := by
  have k : crossed L p ≤ L.length := List.length_filter_le _ _
  rw [two_mul]
  exact Nat.add_le_add (Routine.sort_big _) (Nat.mul_le_mul k (lg_mono k))

def routine (J : Separation) (D : Divergence) : Routine where
  c := F.c + 1
  call := F.call
  guarantee := by
    intro M L p u S a b c
    obtain ⟨s,n,t,m⟩ := clip_solid F S a b c
    have h : 2^F.c ≤ 2^(F.c+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    refine ⟨normal_of_solid J D S a s,n.trans (Nat.mul_le_mul_right _ h),?_,
      m.trans (Nat.mul_le_mul_right _ h)⟩
    apply t.trans
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (intersect_cost L p)

include F in
theorem constructed (J : Separation) (D : Divergence) :
    ∃ T : HalfClip, ∀ V p, canSlice V p → ∀ u,
      (T.get V p u).material = V.material ∩ half p u ∧ Embedded (T.get V p u) ∧
      (T.get V p u).n ≤ 2^T.c * V.n ∧ T.time V p u ≤ 2^T.c * sortCost V.n ∧
      T.spaceUsed V p u ≤ 2^T.c * V.n := by
  let T := (routine F J D).clip J D
  exact ⟨T,fun V p h u => ⟨T.shape V p h u,T.embedded V p h u,T.cost V p h u⟩⟩

end SmallCover.Draft.Clip.Position.Raw

