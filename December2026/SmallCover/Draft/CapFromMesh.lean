import SmallCover.Draft.MarkedSlice

/-! Convert ordinary oriented cap triangles to a connected cover of the whole open section. The coverage proof uses the frontier of one clipped mesh. Connectivity uses the orientations of both meshes and regular openness. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set Filter Topology
namespace Position
variable {D : Surface} {p : Blade}
namespace Marked
variable (R : Marked D p) (h : canSlice D p)
include h
theorem heart_material (i : Fin R.n) : heart (R.tri i) ⊆ D.material := by
  intro x a
  obtain ⟨W,sub,op,m⟩ := mem_nhds_iff.mp ((R.inner h i a false).and (R.inner h i a true))
  have v : W ⊆ closure D.material := by
    intro y hy
    have g : (y ∈ half p false → y ∈ D.material) ∧ (y ∈ half p true → y ∈ D.material) := sub hy
    rcases lt_trichotomy (y p.1) (p.2:ℝ) with l|l|l
    · exact subset_closure (g.1 l)
    · apply closure_mono (s:=W ∩ half p false) _ (op.inter_closure ⟨hy,plane_closure l false⟩)
      rintro z ⟨w,k⟩
      exact (sub w).1 k
    exact subset_closure (g.2 l)
  exact h.1.solid.subset (interior_maximal v op m)

theorem linked (i : Fin R.n) : IsConnected (R.patch i) :=
  (heart_dense _).1.subset_closure (subset_inter (heart_inside _) (R.heart_material h i))
    (inter_subset_left.trans (heart_dense _).2)

theorem section_eq : ⋃ i, R.patch i = D.material ∩ plane p := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨i,u,v⟩ := mem_iUnion.mp hx
    exact ⟨v,R.coplanar h i u⟩
  rintro x ⟨m,g⟩
  have z : x ∈ frontier (R.get false).material := by
    rw [(R.get false).op.frontier_eq,R.shape h]
    exact ⟨D.op.inter_closure ⟨m,plane_closure g false⟩,fun t =>
      (show x p.1 < (p.2:ℝ) from t.2).ne g⟩
  rw [← (R.get false).walls] at z
  obtain ⟨s,k⟩ := mem_iUnion.mp z
  rw [(R.result h false).mesh] at k
  obtain ⟨f,r,t⟩ := mem_iUnion₂.mp k
  rcases R.provenance h f (listed r) with l|⟨i,rfl⟩
  · exact ((l t).2 (D.op.interior_eq.symm.subset m)).elim
  exact mem_iUnion.mpr ⟨i,t,m⟩

omit h in
def toCut : Cut D p (canSlice D p) where
  get := R.get
  n := R.n
  cap := R.patch
  face := R.shell
  shape := R.shape
  cover := R.section_eq
  connected := R.linked
  onShell := R.marked_side
  time := R.time
  space := R.space
end Marked

structure Capper where
  c : ℕ
  run : ∀ D p, Marked D p
  cost : ∀ D p, canSlice D p → let r := run D p
    r.n ≤ 2^c * D.n ∧ (∀ u, (r.get u).n ≤ 2^c * D.n) ∧
      r.time ≤ 2^c * sortCost D.n ∧ r.space ≤ 2^c * D.n

def Capper.single (F : Capper) : Single where
  c := F.c
  split D p := (F.run D p).toCut
  output D p a b := (F.run D p).result ⟨a,b⟩
  price D p a b := F.cost D p ⟨a,b⟩
end Position

end SmallCover.Draft.Clip
