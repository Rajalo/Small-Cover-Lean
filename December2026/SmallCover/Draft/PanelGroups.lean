import SmallCover.Draft.PanelView

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
variable (V : View J)

def index : Finset (Finset V.Node) :=
  (Finset.univ.filter (fun i => V.active i = true)).image (V.tab.net V.active)
abbrev Part := ↥V.index
def shape (g : V.Part) := ⋃ j ∈ g.val, V.tab.region j
def wall (g : V.Part) (σ : J → AffineSign) :=
  decide (∃ j ∈ g.val, ∀ t, σ t = .zero ∨ σ t = V.tab.signs j t)
def token (i : V.Node) (p : V.active i = true) : V.Part :=
  ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩⟩

theorem token_exists (g : V.Part) :
    ∃ (i : V.Node) (p : V.active i = true), V.token i p = g := by
  obtain ⟨i,h,e⟩ := Finset.mem_image.mp g.property
  exact ⟨i,(Finset.mem_filter.mp h).2,Subtype.ext e⟩
theorem size : Fintype.card V.Part ≤ 4*(2*Fintype.card J+1)^3 := by
  unfold Part
  rw [Fintype.card_coe]
  exact Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
    (Finset.card_univ.trans_le V.tab.count))

variable {V}
theorem describes.expand (h : V.describes U) (i) (m : V.active i = true) :
    V.shape (V.token i m) = connectedComponentIn U (V.tab.point i) := by
  ext x
  constructor
  · intro w
    obtain ⟨j,v,p⟩ := mem_iUnion₂.mp w
    exact (h.read.join m j p).mp v
  intro w
  obtain ⟨j,p⟩ := V.tab.pick x
  exact mem_iUnion₂.mpr ⟨j,(h.read.join m j p).mpr w,p⟩

theorem describes.closed (h : V.describes U) (g : V.Part) :
    represents V.row (V.wall g) (closure (V.shape g)) := by
  obtain ⟨i,p,rfl⟩ := V.token_exists g
  rw [h.expand i p]
  exact h.read.rim p

theorem describes.unique (h : V.describes U) : Function.Injective V.shape := by
  intro v w e
  obtain ⟨i,p,rfl⟩ := V.token_exists v
  obtain ⟨j,q,rfl⟩ := V.token_exists w
  rw [h.expand i p,h.expand j q] at e
  apply Subtype.ext
  ext u
  change u ∈ V.tab.net V.active i ↔ u ∈ V.tab.net V.active j
  rw [h.read.join p u (V.tab.own u),h.read.join q u (V.tab.own u),e]

theorem describes.parts (h : V.describes U) (g : V.Part) :
    ∃ x ∈ U, V.shape g = connectedComponentIn U x := by
  obtain ⟨i,p,rfl⟩ := V.token_exists g
  exact ⟨_,(h.read _ _ (V.tab.own i)).mp p,h.expand _ p⟩

theorem describes.locate (h : V.describes U) {x} (hx : x ∈ U) :
    ∃ g, x ∈ V.shape g := by
  obtain ⟨i,p⟩ := V.tab.pick x
  have m := (h.read _ _ p).mpr hx
  exact ⟨V.token i m,mem_iUnion₂.mpr ⟨i,finiteReach_start _ _ _,p⟩⟩

theorem describes.mesh (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U)) (g : V.Part) :
    Complex3.MeshOf (output V.row Table.list V.fallback (V.wall g)) (closure (V.shape g)) := by
  obtain ⟨x,hx,e⟩ := h.parts g
  refine output_mesh Table.allRows (h.closed g) ?_ ?_
  · rw [e]
    exact bd.of_isClosed_subset isClosed_closure (closure_mono (connectedComponentIn_subset _ _))
  rw [e]
  exact Subset.antisymm (closure_minimal interior_subset isClosed_closure)
    (closure_mono (interior_maximal subset_closure op.connectedComponentIn))

end View
end SmallCover.Draft.Panels

