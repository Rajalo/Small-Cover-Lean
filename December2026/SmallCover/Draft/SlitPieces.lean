import SmallCover.Draft.InteriorConnected

/-! A finite description after the cut. Each marked bar is replaced
by exactly two closed rectangles. All unmarked bars are kept. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

namespace Cycles
variable {n : ℕ} (D : Cycles n) (i : Fin n) {p : Plane}

def halves := plate (D.a i) (D.l i) (D.b i) (D.t i) ∪
    plate (D.r i) ((D.a i:ℝ)+1) (D.b i) (D.t i)

theorem on_bar (x : p ∈ D.X i) {z : Bar} (hz : z ∈ D.F) (hp : p ∈ full z) :
    z = D.bar i := by
  have w := D.channel_bar i x
  have lo : z.col < (D.bar i).col+1 := by exact_mod_cast (lt_of_le_of_lt hp.1.1 w.1.2)
  have hi : (D.bar i).col < z.col+1 := by exact_mod_cast (lt_of_lt_of_le w.1.1 hp.1.2)
  exact D.subd.gap z hz _ (D.present i) (by omega)
    ⟨Int.cast_le.mp (hp.2.1.trans w.2.2),Int.cast_le.mp (w.2.1.trans hp.2.2)⟩

theorem bar_injective : Function.Injective D.bar := by
  intro j k eq
  by_contra bad
  have z : (((D.bar j).col:ℝ),((D.bar j).bot:ℝ)) ∈ D.C (some j) := by
    rw [D.whole]; exact .inl (D.west j)
  rw [eq] at z
  exact disjoint_left.mp (D.separate (some j) (some k) (fun e => bad (Option.some.inj e)))
    z (by rw [D.whole]; exact .inl (D.west k))

theorem shrink : D.Q ⊆ D.P :=
  (closure_mono (inter_subset_left (s:=interior D.P) (t:=(slits D.a D.b D.t)ᶜ))).trans
    D.orig_parts.regular.subset

theorem half_mem : p ∈ D.halves i ↔ p ∈ full (D.bar i) ∧
    (p.1 ≤ D.l i ∨ D.r i ≤ p.1) := by
  obtain ⟨l,m,r⟩ := D.width i
  change _ ↔ p ∈ plate (D.a i) ((D.a i:ℝ)+1) (D.b i) (D.t i) ∧ _
  simp only [halves,mem_union,plate_mem]
  constructor
  · rintro (⟨⟨a,b⟩,y⟩|⟨⟨a,b⟩,y⟩)
    · exact ⟨⟨⟨a,b.trans (m.trans r).le⟩,y⟩,.inl b⟩
    exact ⟨⟨⟨(l.trans m).le.trans a,b⟩,y⟩,.inr a⟩
  · rintro ⟨⟨⟨a,b⟩,y⟩,u|u⟩
    · exact .inl ⟨⟨a,u⟩,y⟩
    exact .inr ⟨⟨u,b⟩,y⟩

theorem pieces : D.Q = unionOf (D.F \ range D.bar) ∪ ⋃ j, D.halves j := by
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (D.shrink hp)
    by_cases e : z ∈ range D.bar
    · obtain ⟨j,rfl⟩ := e
      right
      refine mem_iUnion.mpr ⟨j,?_⟩
      by_cases x : p ∈ D.X j
      · exact (D.local_cut j x).atPoint.mp hp
      apply (D.half_mem j).mpr
      refine ⟨h,?_⟩
      by_contra! d
      exact x ⟨⟨d.1.le,d.2.le⟩,h.2⟩
    exact .inl (mem_iUnion₂.mpr ⟨z,⟨hz,e⟩,h⟩)
  rintro (w|w)
  · obtain ⟨z,⟨hz,ne⟩,h⟩ := mem_iUnion₂.mp w
    have off : p ∉ ⋃ j, D.X j := by
      intro g
      obtain ⟨j,x⟩ := mem_iUnion.mp g
      exact ne ⟨j,(D.on_bar j x hz h).symm⟩
    exact (D.away off).atPoint.mpr (mem_iUnion₂.mpr ⟨z,hz,h⟩)
  obtain ⟨j,v⟩ := mem_iUnion.mp w
  have h := ((D.half_mem j).mp v).1
  by_cases hit : p ∈ ⋃ k, D.X k
  · obtain ⟨k,x⟩ := mem_iUnion.mp hit
    have eq := D.bar_injective (D.on_bar k x (D.present j) h)
    subst k
    exact (D.local_cut j x).atPoint.mpr v
  exact (D.away hit).atPoint.mpr (mem_iUnion₂.mpr ⟨_,D.present j,h⟩)

end Cycles

end SmallCover.Draft.Mesh.Surgery
