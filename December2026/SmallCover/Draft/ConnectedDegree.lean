import SmallCover.Draft.WholeDegree
import SmallCover.Draft.SolverDegree

/-! The parameter dependence of the connected solver is separated from the input degree. The bound exposes the model-checking factor evaluated at rank and exchange size. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
variable {Polygon : Set XY → Prop}
def maxRows (O : LineOverlay Polygon) (n B M q : ℕ) :=
  let u := overlayBound O n (localBits (placeWidth B M) q) (M*q) q
  u+(M*q+q)^2+u*(M*q+q)^2

def localCap (O : LineOverlay Polygon) (mc : ModelChecking) (n B M q b : ℕ) :=
  connectedTime O mc n (placeWidth B M) M q b

def paramCost (mc : ModelChecking) (M q b : ℕ) := M+q+b+mc.factor ((q+1)^2) b+2

theorem sc_growth (F : Counter) (O : LineOverlay Polygon) (mc : ModelChecking) :
    ∃ d : ℕ, ∀ i : Input,
      sumCost F i (maxRows O i.n i.B i.M i.q) (localCap O mc i.n i.B i.M i.q i.b) ≤
        paramCost mc i.M i.q i.b ^ d * (i.n+i.B+1)^d := by
  let x (i : Input) := i.n+i.B+i.M+i.q+i.b+mc.factor ((i.q+1)^2) i.b
  have a : Major x Input.n := Major.input fun i => by unfold x; omega
  have l : Major x Input.B := Major.input fun i => by unfold x; omega
  have m : Major x Input.M := Major.input fun i => by unfold x; omega
  have z : Major x Input.q := Major.input fun i => by unfold x; omega
  have h : Major x Input.b := Major.input fun i => by unfold x; omega
  have f : Major x (fun i => mc.factor ((i.q+1)^2) i.b) :=
    Major.input fun i => Nat.le_add_left _ _
  have u := Major.tiles O a l m z
  have t := Major.localTime O mc a l m z h f
  have s := ((m.mul z).add z).pow 2
  obtain ⟨d,b⟩ := Major.common F a l m z ((u.add s).add (u.mul s)) t
  refine ⟨d,fun i => (b i).trans ?_⟩
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  have p : 1 ≤ paramCost mc i.M i.q i.b := Nat.succ_pos _
  have e := Nat.mul_le_mul_right (i.n+i.B) p
  rw [one_mul] at e
  rw [mul_add,mul_one]
  unfold x paramCost at *
  omega

end SmallCover.Draft.Scheme
