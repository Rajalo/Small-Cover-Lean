import SmallCover.Draft.TubeHeights
import SmallCover.Draft.MeshExport
import SmallCover.Draft.PaidMarks

/-! Interface to a fixed-dimensional arrangement and simplicial subdivision algorithm. It receives arbitrary families of rational hulls, with no graph, width, separation, ownership or boundary information. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Grid Ray Events
structure Hulls (ι : Type) where
  den : ℤ
  points : ι → CornerId → TripleZ

namespace Hulls
variable {ι : Type}
def piece (F : Hulls ι) (i : ι) :=
  convexHull ℝ (range fun k => liftPoint F.den (F.points i k))
def sized (F : Hulls ι) (w : ℕ) :=
  0 < F.den ∧ F.den ≤ 2^w ∧ ∀ i k j, |F.points i k j| ≤ 2^w
end Hulls

def overlayBudget (C d m w : ℕ) := C*((m+1)*(w+1))^d

/-- This interface is for an arrangement *before* any Boolean operation.
Its labels report membership in individual input hulls on open 3-cells.
It is not given the union or its frontier. The polynomial includes materializing
the complete incidence tables and bit lengths of their rational entries. -/
structure Subdivision where
  C : ℕ
  degree : ℕ
  build : ∀ {ι : Type}, List ι → Hulls ι → Run (Complex3 ι)
  correct : ∀ {ι : Type} (ids : List ι) (F : Hulls ι), (∀ i, i ∈ ids) →
    0 < F.den → (build ids F).val.Valid F.piece
  written : ∀ {ι : Type} (ids : List ι) (F : Hulls ι), (∀ i, i ∈ ids) → 0 < F.den →
    inputHeight (build ids F).val.tri (build ids F).work
  bound : ∀ {ι : Type} (ids : List ι) (F : Hulls ι) (w : ℕ), (∀ i, i ∈ ids) →
    F.sized w →
    let P := overlayBudget C degree ids.length w
    let r := build ids F
    r.work ≤ P ∧ r.val.walls ≤ P ∧ r.val.tets ≤ P ∧ inputHeight r.val.tri P

variable {ι : Type}
def wallSlots (m : ℕ) := 2*(4*m+2)+32
def exportMesh (T : Complex3 ι) (ids : List ι) : Run (List Triple) :=
  ⟨T.boundaryList ids, ∑ _f ∈ Finset.range T.walls, wallSlots ids.length⟩

def assemble (S : Subdivision) (ids : List ι) (F : Hulls ι) : Run (List Triple) :=
  let r := S.build ids F
  let out := exportMesh r.val ids
  ⟨out.val,r.work+bitCharge (2*r.work+r.val.walls+r.val.tets+ids.length+64) out.work⟩

theorem assembly_exact (S : Subdivision) (ids : List ι) (F : Hulls ι)
    (all : ∀ i, i ∈ ids) (p : 0 < F.den)
    (reg : closure (interior (⋃ i, F.piece i)) = ⋃ i, F.piece i) :
    Complex3.MeshOf (assemble S ids F).val (⋃ i, F.piece i) ∧
    (assemble S ids F).val.length ≤ (S.build ids F).val.walls :=
  Complex3.exact_boundary (S.correct ids F all p) all reg

def assemblyTime (m p : ℕ) := p+bitCharge (4*p+m+64) (p*wallSlots m)
theorem assembly_time (S : Subdivision) (ids : List ι) (F : Hulls ι)
    (all : ∀ i, i ∈ ids) {w : ℕ} (h : F.sized w) :
    let p := overlayBudget S.C S.degree ids.length w
    let r := assemble S ids F
    r.work ≤ assemblyTime ids.length p ∧
    ∀ q ∈ r.val, ∀ i j, |(q i j).num| ≤ (2:ℤ)^p ∧ ((q i j).den:ℤ) ≤ (2:ℤ)^p := by
  intro p r
  obtain ⟨a,b,c,d⟩ := S.bound ids F w all h
  constructor
  · apply Nat.add_le_add a
    apply bitCharge_mono
    · unfold p; omega
    change (∑ _f ∈ Finset.range (S.build ids F).val.walls, wallSlots ids.length) ≤ _
    rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ b
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact d i

end SmallCover.Draft.Stars
