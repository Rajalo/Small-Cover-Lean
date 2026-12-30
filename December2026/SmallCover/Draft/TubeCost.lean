import SmallCover.Draft.AssemblyCost
import SmallCover.Draft.TubeProgram

/-! The uniform polynomial cost and output length specialize to the incidence graph, with no extra dependence on the numerical value of the reciprocal allowance. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Events Grid Set Ray
variable {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E] {A : Finset Class}
  (H : E → Class → V) {W : List (Wire E A)} {e : ℚ} {B : ℕ}

theorem hulls_sized (all : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) (size : RatBits e B) :
    (buildHulls H W e).sized (recordWidth B W.length) := by
  unfold Hulls.sized buildHulls
  exact record_size H all r size

theorem tube_budget (S : Subdivision) (all : ∀ w, w ∈ W)
    (r : RangeOK A (e:ℝ)) (size : RatBits e B) :
    let p := overlayBudget S.C S.degree W.length (recordWidth B W.length)
    let mesh := tubeProgram H S W e B
    mesh.work ≤ thickeningTime S B W.length ∧ mesh.val.length ≤ p ∧
      inputHeight mesh.val.get p := by
  have s := hulls_sized H all r size
  have g : closure (interior (bodyUnion H W e)) = bodyUnion H W e :=
    (tube_boundary H S all r B).1.regular
  have z := assemble_budget S W (buildHulls H W e) (recordWidth B W.length) all s g
  dsimp only [tubeProgram,thickeningTime]
  exact ⟨Nat.add_le_add_left z.1 (printerCost B W.length),z.2⟩

end SmallCover.Draft.Stars
