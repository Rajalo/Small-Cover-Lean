import SmallCover.Draft.ListTest

/-! An executable many-one map from an edge list to a budget, a
common denominator and a list of integer rectangles. The represented
closed domain is the union of these rectangles divided by the common
denominator. Duplicate edges and duplicate output rectangles are allowed. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1400000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

open Gadgets

def list_readRow (m a b : ℤ) : Listing (readRow m a b) :=
  listStrand m ((a+7),(b+1)) ((a+8),b) 0 (m+1)
    (fun d => pt m ((a+8),(b+1)) d 1) (fun d => pt m ((a+8),(b+1)) d 1)

def list_jumpRow (m a b : ℤ) : Listing (jumpRow m a b) :=
  listStrand m ((a+8),b) ((a+9),(b+1)) (-m) (m+1)
    (fun d => pt m ((a+9),(b+1)) (d+1) d) (fun d => pt m ((a+9),(b+1)) (d+1) d)

def list_readCol (m a b : ℤ) : Listing (readCol m a b) :=
  listStrand m ((a+1),(b+7)) (a,(b+8)) 0 (m+1)
    (fun d => pt m ((a+1),(b+8)) 1 d) (fun d => pt m ((a+1),(b+8)) 1 d)

def list_jumpCol (m a b : ℤ) : Listing (jumpCol m a b) :=
  listStrand m (a,(b+8)) ((a+1),(b+9)) (-m) (m+1)
    (fun d => pt m ((a+1),(b+9)) d (d+1)) (fun d => pt m ((a+1),(b+9)) d (d+1))

def list_pin70 (m a b : ℤ) : Listing (pin70 m a b) :=
  listPin m ((a+7),b) (ver m (a+7) b 0)

def list_pin90 (m a b : ℤ) : Listing (pin90 m a b) :=
  listPin m ((a+9),b) (ver m (a+9) b 0)

def list_pin07 (m a b : ℤ) : Listing (pin07 m a b) :=
  listPin m (a,(b+7)) (hor m a (b+7) 0)

def list_pin09 (m a b : ℤ) : Listing (pin09 m a b) :=
  listPin m (a,(b+9)) (hor m a (b+9) 0)


def listCross (m a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :
    Listing (crossing m a b ok) :=
  let t0 := listGlued m a b ok
  let t1 := t0.add (listY m (a+4) (b+2) (b+3))
  let t2 := t1.add (listDown m (a+5) (b+2))
  let t3 := t2.add (listX m (b+1) (a+5) (a+7))
  let t4 := t3.add (listX m (b+4) (a+2) (a+4))
  let t5 := t4.add (listDown m (a+2) (b+5))
  let t6 := t5.add (listY m (a+1) (b+5) (b+7))
  let t7 := t6.add (listY m (a+5) (b+4) (b+5))
  let t8 := t7.add (listUp m (a+6) (b+6))
  let t9 := t8.add (listX m (b+6) (a+6) (a+8))
  let t10 := t9.add (listDown m (a+9) (b+6))
  let t11 := t10.add (listY m (a+9) (b+1) (b+5))
  let t12 := t11.add (listX m (b+3) (a+5) (a+6))
  let t13 := t12.add (listUp m (a+7) (b+4))
  let t14 := t13.add (listY m (a+7) (b+4) (b+8))
  let t15 := t14.add (listDown m (a+7) (b+9))
  let t16 := t15.add (listX m (b+9) (a+1) (a+6))
  let t17 := t16.add (list_readRow m a b)
  let t18 := t17.add (list_jumpRow m a b)
  let t19 := t18.add (list_readCol m a b)
  let t20 := t19.add (list_jumpCol m a b)
  let t21 := t20.add (listX m b (a+7) (a+9))
  let t22 := t21.add (listY m a (b+7) (b+9))
  let t23 := t22.add (list_pin70 m a b)
  let t24 := t23.add (list_pin90 m a b)
  let t25 := t24.add (list_pin07 m a b)
  let t26 := t25.add (list_pin09 m a b)
  t26

def listRows (m : ℤ) {k : ℕ} (i : Fin k) : Listing (rows m i) :=
  listFrame m (-o i) (span k+o i) (-o i) (o i) false

def listCols (m : ℤ) {k : ℕ} (i : Fin k) : Listing (cols m i) :=
  listFrame m (-o i-20) (o i) (-o i-20) (span k+o i+20) true

def edgeDecision {m : ℕ} (E : Edges m) : DecidableRel (graphOf E) := by
  intro a b
  unfold graphOf adjacent
  infer_instance

def allowedDecision {k : ℕ} (G : ℤ → ℤ → Prop) [DecidableRel G] (i j : Fin k) :
    DecidableRel (allowed G i j) := by
  intro a b
  unfold allowed
  by_cases e : i = j
  · rw [if_pos e]; infer_instance
  · rw [if_neg e]; infer_instance

def listStation {k : ℕ} (G : ℤ → ℤ → Prop) [DecidableRel G] (m : ℤ)
    (i j : Fin k) : Listing (station G m i j) :=
  letI := allowedDecision G i j
  ((listRows m i).add (listCols m j)).add (listCross m (o j) (o i) (allowed G i j))

def listNetwork (G : ℤ → ℤ → Prop) [DecidableRel G] (m k : ℕ) :
    Listing (network G m k) :=
  Listing.all (S:=fun i : Fin k => ⋃ j, station G m i j)
    (fun i => Listing.all (listStation G m i))

def countBlocks (k : ℕ) : ℕ := by
  letI inst : DecidablePred (fun z : Addr => occupied k z.1 z.2) := by
    intro z
    dsimp only
    unfold occupied row col rail
    infer_instance
  exact ((axis k ×ˢ axis k).filter (fun z => occupied k z.1 z.2)).card

theorem countBlocks_eq (k : ℕ) : countBlocks k = (blocks k).card := by
  unfold countBlocks blocks
  congr 1
  ext v
  simp only [Finset.mem_filter]

structure Drawing where
  budget : ℕ
  denominator : ℤ
  faces : List Rect
  deriving Repr

def compileEdges {m : ℕ} (E : Edges m) (k : ℕ) : Drawing :=
  letI := edgeDecision E
  let K := countBlocks k
  let D := len (max m 4 : ℕ)
  let raw := (listNetwork (graphOf E) (max m 4) k).data
  ⟨K,8*(K:ℤ)*D+2,raw.map (thick K)⟩

def reduceGraph {m : ℕ} (input : List (Fin m × Fin m)) (k : ℕ) : Drawing :=
  compileEdges input.toFinset k

noncomputable def Drawing.region (d : Drawing) :=
  unitImage d.denominator (material {e | e ∈ d.faces})

theorem compiler_budget {m : ℕ} (E : Edges m) (k : ℕ) :
    (compileEdges E k).budget = (blocks k).card := countBlocks_eq k

theorem compiler_scale {m : ℕ} (E : Edges m) (k : ℕ) :
    (compileEdges E k).denominator = width (max m 4) k := by
  simp only [compileEdges,width,side,countBlocks_eq]

theorem compiler_faces {m : ℕ} (E : Edges m) (k : ℕ) :
    {e | e ∈ (compileEdges E k).faces} =
    thick (blocks k).card '' network (graphOf E) (max m 4) k := by
  ext v
  simp only [compileEdges,mem_setOf_eq,List.mem_map,Listing.spec,countBlocks_eq,mem_image]

theorem compiler_region {m k : ℕ} (E : Edges m) (hk : 2 ≤ k) :
    (compileEdges E k).region = fromGraph E k := by
  have n := network_net (graphOf E) (show 4 ≤ max m 4 by omega) (show 0 < k by omega)
  rw [Drawing.region,compiler_scale,compiler_faces,fromGraph,output,domain,
    scaled_rectangles (budget_pos (by omega)) n.body.2.1]

theorem executable_reduction {m k : ℕ} (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    let d := reduceGraph input k
    0 < d.denominator ∧ d.budget ≤ (120*k+41)^2 ∧ polygon d.region ∧
    ((∃ L ≤ d.budget, unitCover d.region L) ↔ finiteClique input.toFinset k) ∧
    ((∃ L ≤ d.budget, HasBoxes 1 d.region L) ↔ finiteClique input.toFinset k) := by
  dsimp only [reduceGraph]
  rw [compiler_region _ hk,compiler_budget,compiler_scale]
  obtain ⟨poly,size,h1,h2⟩ := finite_reduction input.toFinset hk
  exact ⟨width_pos (by omega) k,size,poly,h1,h2⟩

end SmallCover.Draft.Mesh
