import SmallCover.Draft.TubeAtlas
import SmallCover.Draft.PriceDegree

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

open Scheme Ray

/-! Size of the actual incidence scan. Each sample triple makes at most
one scan of the sign table to find an exterior coface. We charge even
failed tests and budget a quadratic deduplication of the triples. -/
def sampleLimit (n : ℕ) := 4*(2*n+1)^3
def rowBits (w : ℕ) := 8*w+5
def sampleBits (w : ℕ) := 616*(rowBits w)+248
def scanSlots (n k : ℕ) := 4096*(n+1)^2*(k+1)^6
def regBits (n w : ℕ) := 64*(sampleBits w+1)+64*(n+1)
def fanTime (n w : ℕ) :=
  Lattice.arrangementTime n (rowBits w) +
    bitCharge (regBits n w) (scanSlots n (sampleLimit n))
def totalTime (B m : ℕ) :=
  printerCost B m + fanTime (m*72+1) (recordWidth B m)
def totalSize (B m : ℕ) :=
  totalTime B m + sampleLimit (m*72+1)^3 + sampleBits (recordWidth B m)

variable {I : Type} (ids : List I) (F : Hulls I)
def scan (w : ℕ) : Run (List Triple) :=
  let R := allRows (corner F)
  let rows := rowList ids
  let u := Lattice.arrange rows none (A R) (rhs R) (rowBits w)
  ⟨output R rows none (unionMask ids), u.work +
    bitCharge (regBits rows.length w) (scanSlots rows.length u.val.card)⟩
theorem scan_bounds {w : ℕ} (h : F.sized w) :
    (scan ids F w).work ≤ fanTime (ids.length*72+1) w ∧
    (scan ids F w).val.length ≤ sampleLimit (ids.length*72+1)^3 ∧
    inputHeight (scan ids F w).val.get (sampleBits w) := by
  let R := allRows (corner F)
  let rows := rowList ids
  have z : ∀ i, (R i).sized (rowBits w) := rowList_size (corner_bits h)
  rw [← rowList_length ids]
  refine ⟨Nat.add_le_add (sample_time R rows none z).1 ?_,output_count _ _ _ _,
    output_height _ _ _ _ z⟩
  apply bitCharge_mono le_rfl
  have a := sample_count R rows none
  change scanSlots rows.length (pts R rows none).card ≤ scanSlots rows.length (sampleLimit rows.length)
  unfold scanSlots sampleLimit
  gcongr

theorem uniform : ∃ d : ℕ, ∀ B m : ℕ, totalSize B m ≤ (B+m+2)^d := by
  let x := fun p : ℕ × ℕ => p.1+p.2
  have b : Major x Prod.fst := Major.input fun _ => Nat.le_add_right _ _
  have m : Major x Prod.snd := Major.input fun _ => Nat.le_add_left _ _
  let c := Major.num x
  have cnt := (c 2).mul m
  have w : Major x (fun i => recordWidth i.1 i.2) :=
    (((c 11).add (b.add (c 7))).add (((b.add (c 7)).add
      ((c 7).add ((cnt.add (c 1)).mul (c 6)))).mul (c 3))).add (c 2)
  have n := (m.mul (c 72)).add (c 1)
  have k := (c 4).mul ((((c 2).mul n).add (c 1)).pow 3)
  have v := ((c 8).mul w).add (c 5)
  have s := ((c 616).mul v).add (c 248)
  have reg := ((c 64).mul (s.add (c 1))).add ((c 64).mul (n.add (c 1)))
  have part := (n.arr v).add (reg.charge (((c 4096).mul ((n.add (c 1)).pow 2)).mul
    ((k.add (c 1)).pow 6)))
  have pre := ((c 256).mul (w.add (c 1))).charge
    (((c 64).mul ((cnt.add (c 1)).pow 2)).add
      (((m.mul (c 16)).mul (c 3)).mul ((c 512).add ((c 64).mul (cnt.add (c 1))))))
  have bound : Major x (fun i => totalSize i.1 i.2) := ((pre.add part).add (k.pow 3)).add s
  obtain ⟨d,h⟩ := bound
  exact ⟨d,fun B m => h (B,m)⟩

variable {E V : Type} [DecidableEq E] [DecidableEq V] {A : Finset Class}
    (H : E → Class → V) {W : List (Wire E A)} {e : ℚ} {B : ℕ}
def triangulate (W : List (Wire E A)) (e : ℚ) (B : ℕ) : Run (List Triple) :=
  let result := scan W (buildHulls H W e) (recordWidth B W.length)
  ⟨result.val,printerCost B W.length+result.work⟩

variable [Fintype E] [Nonempty E]
theorem thickening (all : ∀ i, i ∈ W) (r : RangeOK A (e:ℝ)) (ne : A.Nonempty)
    (sz : RatBits e B) :
    let out := triangulate H W e B
    Complex3.MeshOf out.val (bodyUnion H W e) ∧
    Triangulated out.val.get (charts '' bodyUnion H W e) ∧
    out.work ≤ totalTime B W.length ∧
    out.val.length ≤ sampleLimit (W.length*72+1)^3 ∧
    inputHeight out.val.get (sampleBits (recordWidth B W.length)) := by
  intro out
  obtain ⟨co,_,_,reg,_⟩ := tube_geometry H all r ne
  have mesh : Complex3.MeshOf out.val (bodyUnion H W e) :=
    output_mesh (rowList_mem all) (union_exact H all r) co reg
  obtain ⟨t,c,h⟩ := scan_bounds W _ (hulls_sized H all r sz)
  exact ⟨mesh,mesh_export mesh,Nat.add_le_add_left t _,c,h⟩

end SmallCover.Draft.Stars.Fans
