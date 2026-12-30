import SmallCover.Draft.SlitBanks

/-! Apply the separation argument to the actual first-hit channels.
If an old hole arc loses a point, it was taken by a different channel
whose bottom is strictly lower. This supplies the height order from
the geometry even when some holes have equal greatest heights. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Cycles
variable {n : ℕ} (D : Cycles n) (i : Fin n) {p : Plane}

theorem on_arc (j : Option (Fin n)) (hp : p ∈ D.R j) :
    p ∈ frontier D.Q ∨ p ∈ ⋃ i, D.X i := by
  by_cases h : p ∈ ⋃ i, D.X i
  · exact .inr h
  left
  apply (D.away h).rim.mpr
  rw [P,D.surface]
  exact mem_iUnion.mpr ⟨j,D.old j hp⟩

theorem own_bank (u : p ∈ D.R (some i)) (x : p ∈ D.X i) : p ∈ frontier D.Q := by
  apply (D.banks i x).mpr
  have z : p.2 = D.b i := le_antisymm (D.maximum i p (D.old _ u)) x.2.1
  rcases u with (g|g)|g
  · have w := (D.channel_bar i x).1
    have bad := D.clear i p.1 w.1 w.2
    change (p.1,D.b i) ∉ D.rest i at bad
    exact False.elim (bad (by rw [← z]; exact g))
  · exact .inl (le_antisymm g.1.2 x.1.1)
  exact .inr (le_antisymm x.1.2 g.1.1)

theorem lower_loss (u : p ∈ D.R (some i)) (miss : p ∉ frontier D.Q) :
    ∃ j, D.b j < D.b i ∧ p ∈ D.X j := by
  obtain ⟨j,x⟩ := mem_iUnion.mp ((D.on_arc _ u).resolve_left miss)
  have ne : j ≠ i := by
    rintro rfl
    exact miss (D.own_bank _ u x)
  have v := D.old _ u
  have a : D.b j < p.2 := by
    apply lt_of_le_of_ne x.2.1
    intro e
    have m : p ∈ D.C (some j) := by
      have h := D.bottom j x.1
      rwa [e] at h
    exact disjoint_left.mp (D.separate _ _ (fun e => ne (Option.some.inj e))) m v
  exact ⟨j,a.trans_le (D.maximum i p v),x⟩

theorem setup : Cuts D.R D.X D.b (frontier D.Q) := by
  refine ⟨isClosed_frontier,D.rim_subset,D.arcs,?_,D.gap,?_,D.top_link,
    fun p hp => D.on_arc none hp,?_,?_⟩
  · intro j
    exact ⟨plate_closed,(isConnected_Icc (D.width j).2.1.le).prod
      (isConnected_Icc (D.height j).le)⟩
  · intro j
    exact ⟨(D.l j,D.b j),⟨⟨le_rfl,(D.width j).2.1.le⟩,le_rfl,(D.height j).le⟩,
      (D.ports j).1⟩
  · intro j p hp
    by_cases z : p ∈ frontier D.Q
    · exact .inl z
    obtain ⟨k,a,x⟩ := D.lower_loss j hp z
    exact .inr (mem_iUnion₂.mpr ⟨k,a,x⟩)
  intro j p hp
  have s := (D.banks j hp.2).mp hp.1
  refine ⟨_,D.both j s,vert_conn _ (D.height j).le,⟨rfl,hp.2.2⟩,
    (p.1,D.b j),⟨rfl,le_rfl,(D.height j).le⟩,?_⟩
  rcases s with e|e
  · rw [e]; exact (D.ports j).1
  rw [e]; exact (D.ports j).2

theorem one_boundary : IsConnected (frontier D.Q) := D.setup.connected

end Cycles

end SmallCover.Draft.Mesh.Surgery

