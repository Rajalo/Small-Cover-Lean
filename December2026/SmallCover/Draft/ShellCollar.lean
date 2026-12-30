import SmallCover.Draft.OrientedShells

/-! Start from open sides and disjoint two-sided collars of single shells. Chambers are the actual connected components of the complement, with no finiteness or nesting hypothesis. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Stars
variable {W : Set Space}

def rooms (W : Set Space) : Set (Set Space) :=
  {R | ∃ x ∈ W, R = connectedComponentIn W x}

theorem room_info (op : IsOpen W) (R : ↥(rooms W)) :
    IsOpen R.val ∧ IsConnected R.val ∧ R.val ⊆ W := by
  obtain ⟨x,hx,eq⟩ := R.property
  rw [eq]
  exact ⟨op.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr hx,
    connectedComponentIn_subset _ _⟩

theorem room_unique {R T : ↥(rooms W)} {x : Space} (a : x ∈ R.val) (b : x ∈ T.val) :
    R = T := by
  obtain ⟨u,_,hu⟩ := R.property
  obtain ⟨v,_,hv⟩ := T.property
  rw [hu] at a
  rw [hv] at b
  exact Subtype.ext (hu.trans ((connectedComponentIn_eq a).trans
    ((connectedComponentIn_eq b).symm.trans hv.symm)))

theorem room_exists {U : Set Space} (c : IsConnected U) (inside : U ⊆ W) :
    ∃ R : ↥(rooms W), U ⊆ R.val := by
  obtain ⟨x,hx⟩ := c.nonempty
  exact ⟨⟨_,x,inside hx,rfl⟩,c.isPreconnected.subset_connectedComponentIn hx inside⟩

structure Collars (S : Type) where
  inn : S → Set Space
  out : S → Set Space
  band : S → Set Space
  inside : ∀ s, IsOpen (inn s)
  outside : ∀ s, IsOpen (out s)
  apart : ∀ s, Disjoint (inn s) (out s)
  surrounds : ∀ s, (inn s ∪ out s)ᶜ ⊆ band s
  wide : ∀ s, IsOpen (band s)
  joined : ∀ s, IsConnected (band s)
  separate : ∀ s t, s ≠ t → Disjoint (band s) (band t)
  twoIn : ∀ s, IsConnected (band s ∩ inn s)
  twoOut : ∀ s, IsConnected (band s ∩ out s)
  base : Space
  farSide : ∀ s, base ∈ out s

variable {S : Type} (F : Collars S)
namespace Collars

def free := ⋂ s, F.inn s ∪ F.out s
theorem free_open [Finite S] : IsOpen F.free :=
  isOpen_iInter_of_finite fun s => (F.inside s).union (F.outside s)
theorem other {s t : S} (ne : s ≠ t) : F.band t ⊆ F.inn s ∪ F.out s := by
  intro x hx
  by_contra hn
  exact disjoint_left.mp (F.separate _ _ ne) (F.surrounds s hn) hx

theorem half_free (s : S) {U} (sub : U ⊆ F.inn s ∪ F.out s) :
    F.band s ∩ U ⊆ F.free := by
  intro x hx
  apply mem_iInter.mpr
  intro t
  by_cases e : t = s
  · subst t
    exact sub hx.2
  exact F.other e hx.1

def inner (s) := Classical.choose (room_exists (F.twoIn s) (F.half_free s subset_union_left))
def outer (s) := Classical.choose (room_exists (F.twoOut s) (F.half_free s subset_union_right))
theorem inner_sub (s) : F.band s ∩ F.inn s ⊆ (F.inner s).val :=
  Classical.choose_spec (room_exists (F.twoIn s) (F.half_free s subset_union_left))
theorem outer_sub (s) : F.band s ∩ F.out s ⊆ (F.outer s).val :=
  Classical.choose_spec (room_exists (F.twoOut s) (F.half_free s subset_union_right))

variable [Finite S]
theorem side_iff (s) (R : ↥(rooms F.free)) {x} (hx : x ∈ R.val) :
    R.val ⊆ F.inn s ↔ x ∈ F.inn s := by
  obtain ⟨_,hc,g⟩ := room_info F.free_open R
  refine ⟨fun h => h hx,fun h => ?_⟩
  exact (hc.isPreconnected.subset_or_subset (F.inside s) (F.outside s) (F.apart s)
    (g.trans (iInter_subset _ s))).resolve_right fun e => disjoint_left.mp (F.apart s) h (e hx)

def diagram : Separation S ↥(rooms F.free) where
  outside := ⟨_,F.base,mem_iInter.mpr fun s => Or.inr (F.farSide s),rfl⟩
  inner := F.inner
  outer := F.outer
  bounded s R := R.val ⊆ F.inn s
  ext s h := disjoint_left.mp (F.apart s)
    (h (mem_connectedComponentIn (show F.base ∈ F.free from
      mem_iInter.mpr fun t => Or.inr (F.farSide t)))) (F.farSide s)
  yes s := by
    obtain ⟨x,hx⟩ := (F.twoIn s).nonempty
    exact (F.side_iff _ _ (F.inner_sub s hx)).mpr hx.2
  no s h := by
    obtain ⟨x,hx⟩ := (F.twoOut s).nonempty
    exact disjoint_left.mp (F.apart s) (h (F.outer_sub s hx)) hx.2
  same s t ne := by
    obtain ⟨x,hx⟩ := (F.twoIn t).nonempty
    obtain ⟨y,hy⟩ := (F.twoOut t).nonempty
    rw [F.side_iff s _ (F.inner_sub t hx),F.side_iff s _ (F.outer_sub t hy)]
    rcases (F.joined t).isPreconnected.subset_or_subset (F.inside s) (F.outside s)
      (F.apart s) (F.other ne) with g|g
    · exact iff_of_true (g hx.1) (g hy.1)
    exact iff_of_false (fun h => disjoint_left.mp (F.apart s) h (g hx.1))
      (fun h => disjoint_left.mp (F.apart s) h (g hy.1))
end Collars

end SmallCover.Draft.Clip
