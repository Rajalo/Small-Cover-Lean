import SmallCover.Draft.PanelAccessGraph

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace View
variable {J : Type} [Fintype J] {U : Set Space} (V : View J) (C : Connectivity)

/-- A component is named by the least active index it contains. -/
def first (i : V.Slot) := V.active (V.read i) = true ∧
  ∀ j : V.Slot, j < i → V.active (V.read j) = true → V.same C i j = false
abbrev Name := {i : V.Slot // V.first C i}
def decode (r : V.Name C) := V.token (V.read r.val) r.property.1

variable {V}
theorem describes.decode_all (h : V.describes U) : Function.Bijective (V.decode C) := by
  have le (u v : V.Name C) (eq : V.decode C u = V.decode C v) : u.val ≤ v.val := by
    by_contra! lt
    have w := (h.compare C _ _ u.property.1 v.property.1).mpr eq
    exact Bool.noConfusion ((u.property.2 v.val lt v.property.1).symm.trans w)
  refine ⟨fun _ _ e => Subtype.ext (le_antisymm (le _ _ e) (le _ _ e.symm)),?_⟩
  intro g
  let D := Finset.univ.filter (fun i : V.Slot =>
    ∃ p : V.active (V.read i) = true, V.token (V.read i) p = g)
  have dn : D.Nonempty := by
    obtain ⟨q,p,rfl⟩ := V.token_exists g
    obtain ⟨i,rfl⟩ := V.tab.at_bijective.2 q
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p,rfl⟩⟩
  let i := D.min' dn
  obtain ⟨p,e⟩ := (Finset.mem_filter.mp (D.min'_mem dn)).2
  have f : V.first C i := by
    refine ⟨p,fun j lt m => ?_⟩
    by_contra neg
    have s := (h.compare C _ _ p m).mp (Bool.eq_true_of_not_eq_false neg)
    exact not_le_of_gt lt (D.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,m,s.symm.trans e⟩))
  exact ⟨⟨i,f⟩,e⟩

variable (V)
abbrev Label (a : Coord) := (V.voxel a).Name C
def atom {a} (r : V.Label C a) : V.Vertex := ⟨a,(V.voxel a).decode C r⟩

variable {a c : Coord}
/-- The two projected sign words refer to the same point on a shared face.
No incidence list is used to answer this test. -/
def incident (r : V.Label C a) (s : V.Label C c) (σ : Plus (Plus J) → AffineSign) : Prop :=
  let l := σ ∘ Sum.inl
  let k := Sum.elim (l ∘ Sum.inl) (σ ∘ Sum.inr)
  seam a c l ∧ V.ok (l ∘ Sum.inl) = true ∧
    (V.voxel a).testWall C r.val l = true ∧ (V.voxel c).testWall C s.val k = true

theorem incident_iff (r : V.Label C a) (s : V.Label C c) (σ) :
    V.incident C r s σ ↔ V.contact (V.atom C r) (V.atom C s) σ := by
  unfold incident
  dsimp only
  rw [(V.voxel a).testWall_eq C r.val r.property.1,
    (V.voxel c).testWall_eq C s.val s.property.1]
  rfl

def adjacent (r : V.Label C a) (s : V.Label C c) : Prop :=
  ∃ i : (V.pair a c).Slot, V.incident C r s ((V.pair a c).tab.signs ((V.pair a c).read i))

variable {V}
theorem describes.patches (h : V.describes U) (r : V.Label C a) (s : V.Label C c) (x : Space) :
    V.incident C r s (key (V.pair a c).tab.D x) ↔
      across a c x ∧ x ∈ U ∧ x ∈ closure (V.patch (V.atom C r)) ∧
      x ∈ closure (V.patch (V.atom C s)) :=
  (V.incident_iff C r s _).trans (h.contact _ _ x)

theorem describes.edge_test (h : V.describes U) (op : IsOpen U)
    (r : V.Label C a) (s : V.Label C c) :
    V.adjacent C r s ↔ faceEdge U V.address V.patch (V.atom C r) (V.atom C s) := by
  rw [← h.links op]
  constructor
  · rintro ⟨i,m⟩
    exact ⟨(V.pair a c).read i,(V.incident_iff C r s _).mp m⟩
  rintro ⟨q,m⟩
  obtain ⟨i,rfl⟩ := (V.pair a c).tab.at_bijective.2 q
  exact ⟨i,(V.incident_iff C r s _).mpr m⟩

end View
end SmallCover.Draft.Panels
