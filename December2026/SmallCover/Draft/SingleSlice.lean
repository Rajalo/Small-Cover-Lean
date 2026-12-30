import SmallCover.Draft.InitialPosition
import SmallCover.Draft.BoxCuts

/-! Reduce repeated clipping to an ordinary single-plane operation on an embedded, oriented triangle mesh. The ordinary operation knows no shift or grid and supplies no admissibility invariant. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set Filter Topology
namespace Position
def corners (f : Facet) : Set Space := {f.1,f.2.1,f.2.2}
def panel (f : Facet) := convexHull ℝ (corners f)
def faceList (D : Surface) :=
  (List.finRange D.count).flatMap D.faces

/-- Geometric representation by outward oriented triangles. The last condition
fixes the sign convention in a neighborhood of each strictly interior point. -/
structure Embedded (D : Surface) : Prop where
  compact : IsCompact (closure D.material)
  solid : interior (closure D.material) = D.material
  size : (faceList D).length ≤ 5*D.n
  verts : ∀ s, (↑(D.panels s).verts : Set Space) = ⋃ f ∈ D.faces s, corners f
  mesh : ∀ s, frontier (D.C.inn s) = ⋃ f ∈ D.faces s, panel f
  proper : ∀ f ∈ faceList D, ∃ x, vol f.1 f.2.1 f.2.2 x ≠ 0
  shared : (faceList D).Pairwise fun f g => panel f ≠ panel g ∧
    panel f ∩ panel g = convexHull ℝ (corners f ∩ corners g)
  outward : ∀ f ∈ faceList D, ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a+b+c = 1 →
    ∀ᶠ y in 𝓝 (a • f.1 + b • f.2.1 + c • f.2.2),
      y ∈ D.material ↔ vol f.1 f.2.1 f.2.2 y < 0

  /-- The solid is a manifold with boundary, including at edges and vertices. -/
  flat : ∀ x ∈ frontier D.material, ∃ U V : Set Space, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧
    ∃ h : U ≃ₜ V, ∀ y : U, y.val ∈ D.material ↔ (h y).val 0 < 0

/-- A single mesh slice. Both sides use the same planar connected patches.
Its contract refers only to this surface and this cutting plane. -/
structure Single where
  c : ℕ
  split : ∀ D p, Cut D p (Embedded D ∧ ordinary D.material p)
  output : ∀ D p, Embedded D → ordinary D.material p → ∀ u, Embedded ((split D p).get u)
  price : ∀ D p, Embedded D → ordinary D.material p → let r := split D p
    r.n ≤ 2^c * D.n ∧ (∀ u, (r.get u).n ≤ 2^c * D.n) ∧
      r.time ≤ 2^c * sortCost D.n ∧ r.space ≤ 2^c * D.n

def adapt {D : Surface} {p : Blade} {A B : Prop} (g : B → A) (s : Cut D p A) : Cut D p B where
  get := s.get
  n := s.n
  cap := s.cap
  face := s.face
  time := s.time
  space := s.space
  shape := fun h => s.shape (g h)
  cover := fun h => s.cover (g h)
  connected := fun h => s.connected (g h)
  onShell := fun h => s.onShell (g h)

def Single.cutter (F : Single) : Cutter where
  ok D := Embedded D ∧ position D.material
  cut D p := adapt (fun h => ⟨h.1,admissible h.2 p⟩) (F.split D p)
  c := F.c
  valid := by
    intro D h p u
    have g := admissible h.2 p
    refine ⟨F.output D p h.1 g u,?_⟩
    change position (((F.split D p).get u).material)
    rw [(F.split D p).shape ⟨h.1,g⟩]
    exact preserved h.2 p u
  size := fun D h p => F.price D p h.1 (admissible h.2 p)

variable {D : Surface} {n : ℕ} {U : Set Space} {M : Fin n → Triple}
theorem ready (F : Single) (S : Simplicial M U)
    (e : Embedded D) (d : D.material = move M U) : F.cutter.ok D :=
  ⟨e,d.symm ▸ shifted_position S⟩
end Position

end SmallCover.Draft.Clip
