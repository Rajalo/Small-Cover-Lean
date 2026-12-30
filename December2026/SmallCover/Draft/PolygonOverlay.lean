import SmallCover.Draft.AxisOverlay
import SmallCover.Draft.DistrictCoordinates
import SmallCover.Draft.PaidMarks

/-! The external planar primitive is independent of local search. It overlays a rational polygon and an arbitrary finite list of x and y coordinates. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Grid Grid.DistrictData Exchange Ray Set
def xy : Plane ≃ₜ XY where
  toFun p := ![p.1,p.2]
  invFun p := (p 0,p 1)
  left_inv p := rfl
  right_inv p := by funext i; fin_cases i <;> rfl
  continuous_toFun := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    exact continuous_snd
  continuous_invFun := by fun_prop

def polyXY (P : Set Plane) := xy '' P
theorem regular_xy {n : ℕ} {E : Fin n → Edge} {P : Set Plane} (h : Boundary E P) :
    closure (interior (polyXY P)) = polyXY P := by
  rw [polyXY,← xy.image_interior,← xy.image_closure,h.regular]

abbrev Tables := Σ t : ℕ, Overlay t
def overlayTime (C p n B k R : ℕ) := C*(n+B+k+R+1)^p

/-- Input geometry for point location. The ray premise is derived from the embedded
edge list by Ray.polygon_parity. The predicate is invariant under district scaling. -/
structure Presented {n : ℕ} (E : Fin n → Edge) (P : Set Plane) : Prop where
  compact : IsCompact P
  parity : PolygonParity E P
  proper : ∀ i, E i 0 ≠ E i 1

theorem Presented.scale {n q : ℕ} {E : Fin n → Edge} {P : Set Plane} (h : Presented E P)
    (a : Origin) (z : 0 < q) : Presented (localList a q E) (localSet a q P) := by
  refine ⟨h.compact.image (units a z).continuous,scale_parity h.parity a z,?_⟩
  intro i e
  apply h.proper i
  funext j
  exact sub_left_inj.mp (mul_left_cancel₀ (show (q:ℚ) ≠ 0 by positivity)
    (show (q:ℚ)*(E i 0 j-a j)=q*(E i 1 j-a j) from congrFun e j))

structure LineOverlay (Polygon : Set XY → Prop) where
  C : ℕ
  degree : ℕ
  build : ∀ {n : ℕ}, (Fin n → Edge) → Finset ℤ → Run Tables
  correct : ∀ {n : ℕ} {E : Fin n → Edge} {P : Set Plane}, Boundary E P → Presented E P → Polygon (polyXY P) →
    ∀ lines, Diagram (build E lines).val.2 (polyXY P) lines
  time : ∀ {n B R : ℕ} {E : Fin n → Edge} {P : Set Plane}, Boundary E P → Polygon (polyXY P) →
    EdgeHeight E B → ∀ lines : Finset ℤ, (∀ a ∈ lines, |a| ≤ (R:ℤ)) →
      let u := overlayTime C degree n B lines.card R
      (build E lines).work ≤ u ∧ (build E lines).val.1 ≤ u

variable {Polygon : Set XY → Prop} {n B N q : ℕ} {E : Fin n → Edge} {P : Set Plane}
def overlayBound (F : LineOverlay Polygon) (n B N q : ℕ) :=
  overlayTime F.C F.degree n B (N+2*q+1) (N+q)
theorem read_cost (F : LineOverlay Polygon) (h : Boundary E P) (p : Polygon (polyXY P))
    (a : EdgeHeight E B) (N q : ℕ) :
    let r := F.build E (cuts N q)
    let u := overlayBound F n B N q
    r.work ≤ u ∧ r.val.1 ≤ u := by
  have g : ∀ k ∈ cuts N q, |k| ≤ ((N+q:ℕ):ℤ) := by
    intro k m; obtain ⟨l,r⟩ := Finset.mem_Icc.mp m
    rw [abs_le]; omega
  simpa only [cuts_size,overlayBound] using F.time h p a _ g

end SmallCover.Draft.Logic
