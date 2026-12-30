import SmallCover.Draft.PanelImplicit

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace Scratch
open Scheme

/-!
Use only the input list, sign paths, current rational values and indices.
The Fourier--Motzkin rows have fixed depth three. Enumerate those rows
as indices rather than storing the successive matrices. There are at most
eight leaves per index. In back substitution retain the running maximum
and minimum. A single frame allows four sign vectors (the two cells,
their projection and the current comparison), the child stack, and
4096 scalar slots for elimination, projection, counters and ray tests.
Reingold's read-only input head is simulated by a subcall to the edge test.
-/
def rows (n : ℕ) := 10*n+12
def slots (r : ℕ) := 4*(2*r+1)^3
def frame (r : ℕ) := 4096 + 4*r + Walk.path r

theorem pair_size (n : ℕ) :
    Fintype.card (Plus (Plus (Fin n))) ≤ rows n ∧
    Fintype.card (Plus (Fin n)) ≤ rows n ∧
    Fintype.card (MeshInput.Tag n) ≤ rows n ∧ n ≤ rows n := by
  simp [Plus,MeshInput.Tag,rows,Fintype.card_sum,Fintype.card_prod]
  omega

theorem one_frame {r n : ℕ} (z : r ≤ rows n) :
    frame r ≤ 4193*(n+1) := by
  unfold frame
  rw [Walk.memory]
  unfold rows at z
  omega

variable (C : Connectivity)

/-- A read, a complete feasibility scan, and a ray or sign comparison.
At worst all prefixes are revisited per lookup. -/
def access (r : ℕ) := (Lattice.visits r+2)*(Lattice.fmBlock r+1)*(r+2)
def adjacency (r : ℕ) :=
  8*(slots r+1)^2*access r
def connectivity (r : ℕ) :=
  ((slots r+2)^C.degree+1)*(adjacency r+1)
def wall (r : ℕ) :=
  (slots r+1)*(connectivity C r + adjacency r + 1)

/-- For each of the six faces scan every pair of potential identifiers
and every sign witness on that face. Allow two first-index scans, two
wall tests, and the seam comparisons on every iteration. This includes
an independent identifier scan even for atoms with no face contact. -/
def work (n : ℕ) :=
  let r := rows n
  7*(slots r+1)^3*(4*wall C r + 4*adjacency r+1)

/-- Simultaneous frames from the inside out. A material ray scan, its
two enclosing interior indices, a matrix query, the graph algorithm,
a wall scan, two atom identifiers and a common-face witness. Child
scratch is reused across successive iterations, including the six faces. -/
def peak (n : ℕ) := 9*frame (rows n) + C.regs
theorem space (n : ℕ) [NeZero n] :
    peak C n ≤ (75474 + C.regs)*n := by
  have h := one_frame (n:=n) le_rfl
  have p := NeZero.pos n
  have g : C.regs ≤ C.regs*n := Nat.le_mul_of_pos_right _ p
  unfold peak
  rw [add_mul]
  omega

variable {J : Type} [Fintype J]
theorem calls {n : ℕ} (z : Fintype.card J ≤ rows n) (V : View J)
    (i j : V.Slot) :
    V.tab.seq.length ≤ slots (rows n) ∧
    C.queries V.matrix i j ≤ (slots (rows n)+2)^C.degree ∧
    C.scratch V.matrix i j ≤ C.regs ∧
    frame (Fintype.card J) ≤ frame (rows n) := by
  have h : V.tab.seq.length ≤ slots (rows n) := by
    apply V.tab.length.trans
    unfold slots
    gcongr
  obtain ⟨a,b⟩ := C.bound V.matrix i j
  refine ⟨h,a.trans (Nat.pow_le_pow_left (Nat.add_le_add_right h 2) _),b,?_⟩
  unfold frame
  rw [Walk.memory,Walk.memory]
  omega

theorem degree : ∃ d : ℕ, ∀ n, work C n ≤ (n+2)^d := by
  let k := Major.num (id : ℕ → ℕ)
  have a := Major.self (id : ℕ → ℕ)
  have r : Major id rows := ((k 10).mul a).add (k 12)
  have e := ((k 2).mul r).add (k 1)
  have u := (k 4).mul (e.pow 3)
  have v := ((((k 12).mul r).mul (e.pow 3)).add u).add (k 1)
  have w := (k 4096).mul (e.pow 8)
  have x := ((v.add (k 2)).mul (w.add (k 1))).mul (r.add (k 2))
  have m := ((k 8).mul ((u.add (k 1)).pow 2)).mul x
  have y := ((((u.add (k 2)).pow C.degree).add (k 1))).mul (m.add (k 1))
  have b := (u.add (k 1)).mul ((y.add m).add (k 1))
  exact ((k 7).mul ((u.add (k 1)).pow 3)).mul ((((k 4).mul b).add ((k 4).mul m)).add (k 1))

end Scratch
end SmallCover.Draft.Panels
