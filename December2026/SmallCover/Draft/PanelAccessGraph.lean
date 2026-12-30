import SmallCover.Draft.PanelRandomAccess

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

open Relation

/-! Reingold, Undirected Connectivity in Log-Space. The read-only
input tape is an adjacency matrix. Here a one-bit query to that
tape will run the two cell readers. Take the undirected closure
of the supplied relation, including any loops. A degree and a fixed
number of index words suffice uniformly over the input length. -/
structure Connectivity where
  degree : ℕ
  regs : ℕ
  test : {m : ℕ} → (Fin m → Fin m → Bool) → Fin m → Fin m → Bool
  queries : {m : ℕ} → (Fin m → Fin m → Bool) → Fin m → Fin m → ℕ
  scratch : {m : ℕ} → (Fin m → Fin m → Bool) → Fin m → Fin m → ℕ
  bound : ∀ {m} (f : Fin m → Fin m → Bool) i j,
    queries f i j ≤ (m+2)^degree ∧ scratch f i j ≤ regs
  answer : ∀ {m} (f : Fin m → Fin m → Bool) i j,
    test f i j = true ↔ EqvGen (fun u v => f u v = true) i j

theorem lift_path {X Y : Type} {A : X → X → Prop} {B : Y → Y → Prop} (f : X → Y)
    (link : ∀ i j, A i j → B (f i) (f j))
    (x y) (h : EqvGen A x y) : EqvGen B (f x) (f y) := by
  induction h with
  | rel u v h => exact EqvGen.rel _ _ (link _ _ h)
  | refl _ => exact EqvGen.refl _
  | symm _ _ _ ih => exact EqvGen.symm _ _ ih
  | trans _ _ _ _ _ a b => exact EqvGen.trans _ _ _ a b

namespace View
variable {J : Type} [Fintype J] (V : View J) (C : Connectivity)

abbrev Slot := V.tab.Idx
abbrev read := V.tab.atIndex
def matrix (x y : V.Slot) : Bool :=
  decide (CellFlags.edge V.tab.leFace V.active (V.read x) (V.read y))
def same (x y : V.Slot) := C.test V.matrix x y

theorem read_path (x y : V.Slot) :
    V.same C x y = true ↔ V.read y ∈ V.tab.net V.active (V.read x) := by
  rw [same,C.answer,Table.net,finiteReach_iff]
  constructor
  · exact lift_path V.read (fun _ _ h => of_decide_eq_true h) x y
  let e := Equiv.ofBijective V.read V.tab.at_bijective
  intro h
  have g : ∀ i j, CellFlags.edge V.tab.leFace V.active i j →
      V.matrix (e.symm i) (e.symm j) = true := by
    intro i j a
    have w (u) : V.read (e.symm u) = u := e.apply_symm_apply u
    rw [matrix,decide_eq_true_eq,w,w]
    exact a
  have p := lift_path (B:=fun u v => V.matrix u v = true) e.symm g _ _ h
  change EqvGen _ (e.symm (e x)) (e.symm (e y)) at p
  simpa only [Equiv.symm_apply_apply] using p

/-- Evaluate a closed component at a query sign. No set of reached
vertices is stored. The running index is the only loop state. -/
def testWall (i : V.Slot) (σ : J → AffineSign) : Bool :=
  decide (∃ j : V.Slot, V.same C i j = true ∧
    ∀ t, σ t = .zero ∨ σ t = V.tab.signs (V.read j) t)

theorem testWall_eq (i : V.Slot) (p : V.active (V.read i) = true) (σ) :
    V.testWall C i σ = V.wall (V.token (V.read i) p) σ := by
  apply Bool.eq_iff_iff.mpr
  rw [testWall,wall,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨j,m,g⟩
    exact ⟨V.read j,(V.read_path C i j).mp m,g⟩
  rintro ⟨j,m,g⟩
  obtain ⟨k,rfl⟩ := V.tab.at_bijective.2 j
  exact ⟨k,(V.read_path C i k).mpr m,g⟩

variable {V} {U : Set Space}
theorem describes.compare (h : V.describes U) (i j : V.Slot)
    (p : V.active (V.read i) = true) (q : V.active (V.read j) = true) :
    V.same C i j = true ↔ V.token (V.read i) p = V.token (V.read j) q := by
  rw [V.read_path,h.read.join p _ (V.tab.own (V.read j))]
  constructor
  · intro m
    apply h.unique
    rw [h.expand _ p,h.expand _ q,connectedComponentIn_eq m]
  intro e
  have g := congrArg V.shape e
  rw [h.expand _ p,h.expand _ q] at g
  rw [g]
  exact mem_connectedComponentIn ((h.read _ _ (V.tab.own (V.read j))).mp q)

end View
end SmallCover.Draft.Panels
