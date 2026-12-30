import SmallCover.Draft.RawSurface

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

open Relation
variable (S : Sheet M L)
include S

theorem touches (a : f ∈ L) (b : g ∈ L) (m : (panel f ∩ panel g).Nonempty) :
    (corners f ∩ corners g).Nonempty := by
  by_cases t : f = g
  · exact ⟨f.1,by simp [corners,t]⟩
  have k := S.shared.forall (fun _ _ h => symm h) a b t
  by_contra n
  rw [k.2,not_nonempty_iff_eq_empty.mp n,convexHull_empty] at m
  exact not_nonempty_empty m

theorem reach (a : f ∈ L) : tag M f = unionPanels (cluster L.toFinset f) := by
  let A := L.toFinset
  let G := cluster A f
  have z : frontier M = unionPanels A := by simp [S.cover,unionPanels,A]
  have m : f ∈ A := List.mem_toFinset.mpr a
  have h : f.1 ∈ unionPanels G := panels_mem (root_mem m) (corner _)
  apply Subset.antisymm _ ((cluster_connected m).subset_connectedComponentIn h
    ((cluster_sub A f).trans z.symm.subset))
  let Y := A \ G
  have c : tag M f ⊆ unionPanels G ∪ unionPanels Y := by
    intro x hx
    obtain ⟨g,b,u⟩ := mem_iUnion₂.mp (z.subset (connectedComponentIn_subset _ _ hx))
    by_cases d : g ∈ G
    · exact Or.inl (panels_mem d u)
    exact Or.inr (panels_mem (Finset.mem_sdiff.mpr ⟨b,d⟩) u)
  intro x k
  by_contra no
  obtain ⟨y,_,r,s⟩ := isPreconnected_closed_iff.mp
    (show IsPreconnected (tag M f) from isPreconnected_connectedComponentIn)
    _ _ (faces_closed G) (faces_closed Y) c ⟨_,(same S a (corner f)).1,h⟩
      ⟨x,k,(c k).resolve_left no⟩
  obtain ⟨u,b,uy⟩ := mem_iUnion₂.mp r
  obtain ⟨v,d,vy⟩ := mem_iUnion₂.mp s
  obtain ⟨ul,p⟩ := Finset.mem_filter.mp b
  obtain ⟨vl,e⟩ := Finset.mem_sdiff.mp d
  exact e (Finset.mem_filter.mpr ⟨vl,p.tail ⟨vl,touches S (List.mem_toFinset.mp ul)
    (List.mem_toFinset.mp vl) ⟨y,uy,vy⟩⟩⟩)

theorem shell_iff (a : f ∈ L) (b : g ∈ L) :
    tag M f = tag M g ↔ ReflTransGen (hop L.toFinset) f g := by
  rw [reach S a]
  constructor
  · intro e
    have h := e.symm.subset (same S b (corner g)).1
    obtain ⟨u,k,t⟩ := mem_iUnion₂.mp h
    obtain ⟨l,p⟩ := Finset.mem_filter.mp k
    exact p.tail ⟨List.mem_toFinset.mpr b,touches S (List.mem_toFinset.mp l) b ⟨_,t,corner _⟩⟩
  intro r
  have d := panels_mem (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr b,r⟩) (corner g)
  change g.1 ∈ unionPanels (cluster L.toFinset f) at d
  rw [← reach S a] at d ⊢
  exact connectedComponentIn_eq d

theorem traversal (a : f ∈ L) (b : g ∈ L) :
    (∃ i, f ∈ rows M L i ∧ g ∈ rows M L i) ↔ ReflTransGen (hop L.toFinset) f g := by
  rw [← shell_iff S a b]
  constructor
  · rintro ⟨i,k,l⟩
    exact (row.mp k).2.trans (row.mp l).2.symm
  intro e
  obtain ⟨i,h⟩ := locate M a
  exact ⟨_,h,row.mpr ⟨b,e.symm.trans (row.mp h).2⟩⟩

end SmallCover.Draft.Clip.Position.Raw

