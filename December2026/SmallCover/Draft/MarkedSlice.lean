import SmallCover.Draft.CapTriangle

/-! Input contract for ordinary plane clipping with oriented triangular caps. The recorded triangles are local to the two output meshes. No material patch, chamber or adjacency data are requested. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set Filter Topology
namespace Position
def reverse (f : Facet) : Facet := (f.1,f.2.2,f.2.1)
def orient (f : Facet) (u : Bool) := if u then reverse f else f
theorem orient_panel (f) (u) : panel (orient f u) = panel f := by
  unfold panel
  congr 1
  cases u <;> ext y <;> simp [orient,reverse,corners,or_comm]

theorem orient_heart (f) (u) : heart f ⊆ heart (orient f u) := by
  cases u with
  | false => exact Subset.rfl
  | true =>
    rintro _ ⟨a,b,c,p,q,r,h,rfl⟩
    exact ⟨a,c,b,p,r,q,by linarith,add_right_comm _ _ _⟩

theorem plane_closure {p : Blade} {x} (a : x ∈ plane p) (u) : x ∈ closure (half p u) := by
  let e : Space → ℝ := Function.eval p.1
  have o : IsOpenMap e := isOpenMap_eval _
  have c : Continuous e := continuous_apply _
  have z : e x = (p.2:ℝ) := a
  cases u with
  | false =>
    change x ∈ closure (e ⁻¹' Iio (p.2:ℝ))
    rw [← o.preimage_closure_eq_closure_preimage c,closure_Iio]
    exact z.le
  | true =>
    change x ∈ closure (e ⁻¹' Ioi (p.2:ℝ))
    rw [← o.preimage_closure_eq_closure_preimage c,closure_Ioi]
    exact z.ge

variable (D : Surface) (p : Blade)
def canSlice := Embedded D ∧ ordinary D.material p
structure Marked where
  get : Bool → Surface
  n : ℕ
  tri : Fin n → Facet
  shell : ∀ u, Fin n → (get u).Id
  time : ℕ
  space : ℕ
  result : canSlice D p → ∀ u, Embedded (get u)
  shape : canSlice D p → ∀ u, (get u).material = D.material ∩ half p u
  record : canSlice D p → ∀ u i, orient (tri i) u ∈ (get u).faces (shell u i)
  coplanar : canSlice D p → ∀ i, panel (tri i) ⊆ plane p
  direction : canSlice D p → ∀ i u y, let f := orient (tri i) u
    vol f.1 f.2.1 f.2.2 y < 0 ↔ y ∈ half p u
  provenance : canSlice D p → ∀ f ∈ faceList (get false),
    panel f ⊆ frontier D.material ∨ ∃ i, f = tri i

variable {D p}
namespace Marked
variable (R : Marked D p) (h : canSlice D p)
def patch (i : Fin R.n) := panel (R.tri i) ∩ D.material
theorem listed {V : Surface} {s : V.Id} {f : Facet} (e : f ∈ V.faces s) : f ∈ faceList V :=
  List.mem_flatMap.mpr ⟨s,List.mem_finRange _,e⟩
include h
theorem marked_side (u : Bool) (i : Fin R.n) : R.patch i ⊆ frontier ((R.get u).C.inn (R.shell u i)) := by
  rw [(R.result h u).mesh]
  intro x a
  exact mem_iUnion₂.mpr ⟨_,R.record h u i,(orient_panel _ u).symm.subset a.1⟩

theorem inner (i : Fin R.n) {x} (a : x ∈ heart (R.tri i)) (u : Bool) :
    ∀ᶠ y in 𝓝 x, y ∈ half p u → y ∈ D.material := by
  obtain ⟨l,m,n,k,q,r,s,e⟩ := orient_heart _ u a
  have g := (R.result h u).outward _ (listed (R.record h u i)) l m n k q r s
  rw [e] at g
  filter_upwards [g] with y t hy
  exact ((R.shape h u).subset (t.mpr ((R.direction h i u y).mpr hy))).1
end Marked
end Position

end SmallCover.Draft.Clip
