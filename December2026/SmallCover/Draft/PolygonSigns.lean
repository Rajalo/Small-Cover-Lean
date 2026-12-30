import SmallCover.Draft.CarrierCells
import SmallCover.Draft.PolygonOverlay
import SmallCover.Draft.TilePrices

/-! Turn the actual polygon edge list into signed planar equations. Interior membership is determined by their signs, even on lower-dimensional cells not occupied by a boundary edge. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set
variable {n : ℕ} {P : Set Plane} {E : Fin n → Edge}
def nx (e : Edge) := e 1 1 - e 0 1
def ny (e : Edge) := e 0 0 - e 1 0
def bias (e : Edge) := -(nx e*e 0 0+ny e*e 0 1)
def normal (e : Edge) : XY →L[ℝ] ℝ :=
  (nx e:ℝ) • ContinuousLinearMap.proj 0 + (ny e:ℝ) • ContinuousLinearMap.proj 1
def proper (E : Fin n → Edge) := ∀ i, E i 0 ≠ E i 1
theorem normal_live (h : proper E) (k : Fin n) : ∃ v, normal (E k) v ≠ 0 := by
  by_contra! g
  have u := g ![1,0]
  have v := g ![0,1]
  simp [normal,nx,ny,sub_eq_zero] at u v
  apply h k
  funext i; fin_cases i
  · exact v
  exact u.symm
theorem edge_value (e : Edge) (t : ℝ) :
    affineValue (normal e) (bias e) (xy (pt e t)) = 0 := by
  simp [affineValue,normal,bias,xy,pt,nx,ny]
  ring

def insideRule (E : Fin n → Edge) (P : Set Plane) (s : Fin n → AffineSign) :=
  (affineCell (normal ∘ E) (fun i => (bias (E i):ℝ)) s ∩ interior (polyXY P)).Nonempty
def signs (E : Fin n → Edge) (x : XY) := fun i =>
  affineSign (affineValue (normal (E i)) (bias (E i)) x)

theorem signs_iff (h : Boundary E P) (p : proper E) (x : XY) :
    insideRule E P (signs E x) ↔ x ∈ interior (polyXY P) := by
  have walls : ∀ y ∈ frontier (polyXY P), ∃ i, affineValue (normal (E i)) (bias (E i)) y = 0 := by
    intro y hy
    rw [polyXY,← xy.image_frontier] at hy
    obtain ⟨z,g,rfl⟩ := hy
    obtain ⟨i,t,_,rfl⟩ := (h.edges z).mp g
    exact ⟨i,edge_value _ _⟩
  have w := Events.carrier_cells (normal ∘ E) (fun i => (bias (E i):ℝ))
    (regular_xy h) (normal_live p) walls
  have e := cellwise_interior _ (affineCell_cover _ _) (affineCell_closure_cellwise _ _) _ w
  have a : x ∈ affineCell (normal ∘ E) (fun i => (bias (E i):ℝ)) (signs E x) :=
    fun i => affineSign_holds _
  exact ⟨fun u => e _ u a,fun u => ⟨x,a,u⟩⟩

theorem normal_bits {B : ℕ} (h : EdgeHeight E B) (i : Fin n) :
    RatBits (nx (E i)) (B+B+1) ∧ RatBits (ny (E i)) (B+B+1) ∧
    RatBits (bias (E i)) (6*B+3) := by
  have x := (h i 1 1).sub (h i 0 1)
  have y := (h i 0 0).sub (h i 1 0)
  exact ⟨x,y,((x.mul (h i 0 0)).add (y.mul (h i 0 1))).neg.mono (by omega)⟩

end SmallCover.Draft.Reuse
