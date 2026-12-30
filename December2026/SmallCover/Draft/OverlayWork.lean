import SmallCover.Draft.SampleHeight
import SmallCover.Draft.PriceDegree
import SmallCover.Draft.PlanarBits

/-! A concrete upper bound pays for the arrangement, all pairwise face tests, all chamber ray tests and each axis label. Its degree is independent of the number and magnitude of the cuts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Grid.DistrictData Lattice
open Scheme
variable {n : ℕ} (E : Fin n → Edge) (L : Finset ℤ)
def count := (points (rows E L) (start n L)).card
def work (E : Fin n → Edge) (L : Finset ℤ) :=
  let a := count E L
  let b := rowsNo n L.card
  let v := fieldSize (width E L)
  reserve E L + bitCharge (digits (v+v+1)+b+a+16) (600000*(a+1)^2*(b+1)^2)

theorem rows_ready (i : IndexOf E L) (k : Fin n) :
    let a := fieldSize (width E L)
    ready (a+a+1) (segmentRay (E k) (pick E L i 0) (pick E L i 1)) := by
  intro a
  have f : smallTriple (flat (E k)) a := fun v j => (flat_size (at_height E) k v j).mono
    (by unfold a fieldSize width; omega)
  have e := (sample_registers E L).2 i
  refine ⟨by decide,?_⟩
  intro r
  fin_cases r
  · exact small_lower f 0 (e 0) false
  · exact small_upper f 0 (e 0) false
  exact small_lower f 1 (e 1) true

structure Case where
  n : ℕ
  E : Fin n → Edge
  B : ℕ
  L : Finset ℤ
  R : ℕ
  he : EdgeHeight E B
  hl : ∀ a ∈ L, |a| ≤ (R:ℤ)
def size (i : Case) := i.n+i.B+i.L.card+i.R

theorem degree : Major size (fun i => work i.E i.L + count i.E i.L) := by
  let c := Major.num size
  have N : Major size Case.n := Major.input fun i => by unfold size; omega
  have B : Major size Case.B := Major.input fun i => by unfold size; omega
  have l : Major size (fun i => i.L.card) := Major.input fun i => by unfold size; omega
  have r : Major size Case.R := Major.input fun i => by unfold size; omega
  have b : Major size (fun i => rowsNo i.n i.L.card) :=
    (((c 3).mul N).add ((c 2).mul l)).add (c 1)
  have w : Major size (fun i => width i.E i.L) :=
    ((((c 6).mul (B.add (c 1))).add (c 3)).add r).mono fun i =>
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (height_bound i.he)) le_rfl)
        (extent_bound i.hl)
  have a : Major size (fun i => count i.E i.L) := by
    apply ((c 4).mul ((((c 2).mul b).add (c 1)).pow 3)).mono
    intro i
    have g := sample_count (rows i.E i.L) (start i.n i.L)
    rw [tags_count] at g
    exact g
  have v := ((c 616).mul w).add (c 248)
  have d := ((c 4).mul (((c 4).mul ((v.add v).add (c 1))).add (c 1))).add (c 1)
  have g := ((d.add b).add a).add (c 16)
  have h := ((c 600000).mul ((a.add (c 1)).pow 2)).mul ((b.add (c 1)).pow 2)
  have y : Major size (fun i => reserve i.E i.L) :=
    (b.arr w).mono fun i => (sample_registers _ _).1
  exact (y.add (g.charge h)).add a

def exponent := Classical.choose degree
theorem cost_le {B R : ℕ} (he : EdgeHeight E B) (hl : ∀ z ∈ L, |z| ≤ (R:ℤ)) :
    work E L + count E L ≤ overlayTime (2^exponent) exponent n B L.card R := by
  let i : Case := ⟨n,E,B,L,R,he,hl⟩
  apply (Classical.choose_spec degree i).trans
  unfold overlayTime
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (show n+B+L.card+R+2 ≤ 2*(n+B+L.card+R+1) by omega) _

def build (E : Fin n → Edge) (L : Finset ℤ) : Ray.Run Tables :=
  ⟨⟨count E L,array E L⟩,work E L⟩

def verified (Polygon : Set XY → Prop) : LineOverlay Polygon where
  C := 2^exponent
  degree := exponent
  build := build
  correct h inp _ L := diagram L h inp (at_height _)
  time := by
    intro n B R E _ _ _ h L hl u
    have a := cost_le E L h hl
    exact ⟨(Nat.le_add_right _ _).trans a,(Nat.le_add_left _ _).trans a⟩

end SmallCover.Draft.OverlayProof
