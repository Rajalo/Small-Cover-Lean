import SmallCover

/-! Boundary and numerical checks for this draft. -/
noncomputable section
open SmallCover SmallCover.Draft
open scoped Classical
namespace Regression

-- The excluded right side prevents two neighboring roots from sharing a square.
example (u : Plane) : ¬ (Half 1 u (0,0) ∧ Half 1 u (1,0)) := by
  rintro ⟨⟨h,_,_,_⟩,⟨_,g,_,_⟩⟩
  dsimp only at h g
  linarith

-- A wire must include its first possible missing tile.
example : ¬ Gadgets.link 4 (-4) (-3) := by
  intro h
  have := h (-4) (by norm_num) (by norm_num)
  omega

-- The j = 0 readout is needed when p = 1.
example : ¬ Gadgets.readout 4 1 0 0 := by
  rw [Gadgets.read_bounds (by norm_num) (by norm_num)]
  norm_num

-- The missing tile at an extreme pair, and a neighboring tile.
example : ¬ Gadgets.strips (Gadgets.canonical 1 4) 1 4 := by
  rw [Gadgets.unique_hole]; simp
example : Gadgets.strips (Gadgets.canonical 1 4) 2 4 := by
  rw [Gadgets.unique_hole]; norm_num

-- Even a closed square with an integral side can be slid using an interior sample.
example : (⌈(1.5:ℝ)-0.75⌉:ℝ) ≤ 1 ∧ (1:ℝ) ≤ (⌈(1.5:ℝ)-0.75⌉:ℝ)+2 := by
  simpa using slide (D:=2) (j:=1) (u:=1.5) (s:=0.75) (x:=1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example (x : Grid.Pt 3) (hx : x ∈ Grid.off 3) :
    Set.ncard {z : Grid.Index 3 | x ∈ Grid.win 1 z} = 8 := Grid.placement_count 1 hx

example : (1:ℝ)/Real.exp 1 ≤ (1-Density.chance 0)^0 := Density.survival 0

example : ((64 : ℝ)/2 - 1 + 1/(2*64)) = 31+1/128 := Stars.numeric_gap

-- The finite row DP can neither lose a required job nor charge it twice.
def twoRows : Sweep.Instance Unit where
  first _ := 0
  last _ := 1
  needs r := if r ≤ 1 then {{()}} else ∅
  valid := by
    intro n X h _ _
    split at h
    · exact ⟨Nat.zero_le _,by assumption⟩
    · simp at h

example (k : ℕ) : (∃ a ∈ Sweep.table twoRows 2, a.2 ≤ k) ↔ 1 ≤ k := by
  rw [Sweep.sweep]
  constructor
  · rintro ⟨A,ha,hk⟩
    obtain ⟨i,hi,_⟩ := ha 0 (by decide) {()} (by simp [twoRows])
    exact (Finset.card_pos.mpr ⟨i,hi⟩).trans_le hk
  · intro h
    refine ⟨{()},?_,by simpa using h⟩
    intro n hn X hx
    have h' : n ≤ 1 := by omega
    simp [twoRows,h'] at hx
    subst X
    exact ⟨(),by simp,by simp⟩
end Regression

namespace MeshRegression
open SmallCover.Draft.Mesh SmallCover.Draft.Gadgets

-- Order four is the first permitted order. In the complete graph, the
-- two loops may select vertices one and two.
example : PointCover 4 (blocks 2).card (points (fun a b => a ≠ b) 4 2) := by
  apply (point_equivalence (by decide : 4 ≤ (4:ℕ)) (fun a h => h rfl)).mpr
  refine ⟨fun i => (i.val:ℤ)+1,?_,?_,?_⟩
  · intro i; dsimp only; omega
  · intro i j h; dsimp only at h; exact Fin.ext (by omega)
  · intro i j ne
    intro h; dsimp only at h
    exact ne (Fin.ext (by omega))

-- For an edgeless graph, even moving the squares off the mesh cannot
-- give a budget-feasible cover of the real point instance.
example : ¬ ∃ K ≤ (blocks 2).card, PointCover 4 K (points (fun _ _ => False) 4 2) := by
  intro h
  have c := (point_budget (m:=4) (k:=2) (G:=fun _ _ => False) (by decide) (by simp)).mp h
  obtain ⟨p,_,_,adj⟩ := c
  exact adj 0 1 (by decide)

-- At an extreme value the bottom strip can degenerate to a line.
example : IsConnected (material (portion 4 0 0 4 1 (fun _ _ => True) .south)) :=
  skeleton_connected (strip_valid 0 0 (p:=4) (q:=1) (m:=4) (by decide) (by decide) .south).1 _
end MeshRegression

namespace FullMeshRegression
open SmallCover.Draft.Mesh

-- This checks the real polygon conclusion, including one-sided edge input.
example : let d := reduceGraph (m:=4) [(0,1)] 2
    polygon d.region ∧ ∃ L ≤ d.budget, unitCover d.region L := by
  obtain ⟨_,_,p,g,_⟩ := executable_reduction (m:=4) [(0,1)] (k:=2) (by decide)
  refine ⟨p, g.mpr ⟨{0,1}, by decide, ?_⟩⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro u (rfl|rfl) v (rfl|rfl) h <;> first | exact False.elim (h rfl) | simp [adjacent]

-- Even an unrestricted cover fails on the empty graph.
example : let d := reduceGraph (m:=4) [] 2
    ¬ ∃ L ≤ d.budget, HasBoxes 1 d.region L := by
  obtain ⟨_,_,_,_,g⟩ := executable_reduction (m:=4) [] (k:=2) (by decide)
  intro d h
  obtain ⟨S,size,all⟩ := g.mp h
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have bad := all u hu v hv ne
  simp [adjacent] at bad

-- Execution checks supplement the proofs. Tests never enter a declaration's proof term.
def checkDrawing (input : List (Fin 4 × Fin 4)) (expected : ℕ) : IO Unit := do
  let d := reduceGraph input 2
  unless d.budget == 2908 && d.denominator == 744450 && d.faces.length == expected do
    throw (IO.userError "unexpected drawing")
  IO.println s!"k=2, edges={input.length}, budget={d.budget}, denominator={d.denominator}, faces={d.faces.length}"

#eval checkDrawing [(0,1)] 80840
#eval checkDrawing [] 80844
end FullMeshRegression

namespace FurtherRegression
open SmallCover.Draft.Mesh SmallCover.Draft.Mesh.Frame

example : ¬ jobs 1 opened 2 :=
  fun h => (by decide : ¬ 3 ≤ 2) (three_required (physical_cut ▸ (show
    jobs 1 (cut (unitImage 160 before) (unitImage 160 trench)) 2 from h)))

example : discoPartition 1 opened 2 := frame_obstruction.2.2.2.2.2.2.1

example : SmallCover.Draft.Exchange.exchangeLimit 1 (1 / 2) = 144 := by
  norm_num [SmallCover.Draft.Exchange.exchangeLimit]
end FurtherRegression

namespace SimplePolygonRegression
open SmallCover.Draft.Mesh SmallCover.Draft.Mesh.Bars SmallCover.Draft.Mesh.Surgery

-- The positive and negative graph cases use the universal proof. We avoid
-- materializing the expanded integer grid of the graph drawings in a test.
example : let d := reduceSimple (m:=4) [(0,1)] 2
    simple d.region ∧ ∃ L ≤ d.budget, discoPartition 1 d.region L := by
  obtain ⟨_,_,_,s,_,c,_⟩ := simple_reduction (m:=4) [(0,1)] (k:=2) (by decide)
  refine ⟨s,c.mpr ⟨{0,1},by decide,?_⟩⟩
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rintro u (rfl|rfl) v (rfl|rfl) h <;> first | exact False.elim (h rfl) | simp [adjacent]

example : let d := reduceSimple (m:=4) [] 2
    simple d.region ∧ ¬ ∃ L ≤ d.budget, HasBoxes 1 d.region L := by
  obtain ⟨_,_,_,s,_,_,c⟩ := simple_reduction (m:=4) [] (k:=2) (by decide)
  refine ⟨s,?_⟩
  intro h
  obtain ⟨S,size,all⟩ := c.mp h
  obtain ⟨u,hu,v,hv,ne⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  have bad := all u hu v hv ne
  simp [adjacent] at bad

example : simple Demo.demoCut.region := Demo.demo_optimum.1
example : discoPartition 1 (simplify ringDemo).region 2 := ring_optimum.2.1

def checkFrame : IO Unit := do
  let f := strips ringDemo.faces
  let tree := simplify ringDemo
  let cut := Demo.demoCut
  unless f.length == 16 && (bridges f).length == 15 && tree.faces.length == 31 &&
      tree.budget == 2 && tree.denominator == 40 do
    throw (IO.userError "unexpected bar tree")
  unless hitHeight ringDemo.faces 2 4 == 5 && cut.budget == 2 && cut.denominator == 160 &&
      cut.faces.length == 9 && cut.faces.contains ((64,128),(67,160)) &&
      cut.faces.contains ((69,128),(96,160)) do
    throw (IO.userError "unexpected first-hit drawing")
  let unchanged := openHoles ringDemo (n:=0) (fun _ => 0) (fun _ => 0)
  unless unchanged.faces == ringDemo.faces.map (enlarge 16) && unchanged.denominator == 80 do
    throw (IO.userError "unexpected empty family")
  IO.println s!"Frame with one hole, K=2. Tree has {f.length} bars and {(bridges f).length} links."
  IO.println s!"First hit at 5 in mesh units. Emitted {cut.faces.length} rectangles over {cut.denominator}."
  IO.println "Empty family preserved all four original faces after scaling."

#eval checkFrame
end SimplePolygonRegression

namespace AddedRegression
open SmallCover.Draft
open scoped Classical
example : Grid.deadline 78 2 = 54 := by decide
example : Grid.deadline 78 3 = 78 := by decide
example : Planar.bit (m:=0) [] 1 1 = false := rfl
example : Stars.vol (Stars.moment 0) (Stars.moment 1)
    (Stars.moment 2) (Stars.moment 3) = 12 := by rw [Stars.moment_det]; norm_num
example : Grid.owner 3 (fun _ => -4) 0 = -2 := by decide
example : Grid.blockColor (fun _ => -1) = 7 := by decide
example : Grid.pickRows ([{1,2},{2,3},{4}] : List (Finset ℕ)) ∅ = {1,2,4} := by decide
example : Grid.pickRows ([{1,2},{2,3},{4}] : List (Finset ℕ)) {2} = {4} := by decide
example : (Set.Ioo (-1:ℝ) 2 ∩ Set.Ioo 2 (2+1)).Nonempty ↔ False := by
  rw [iff_false]
  rintro ⟨x,h,k⟩
  exact (not_le_of_gt h.2) k.1.le
end AddedRegression

namespace RationalTubeRegression
open SmallCover.Draft.Stars

def checkCoordinates : IO Unit := do
  let e : ℚ := 1/20
  let v : Node Unit Unit := .tip ()
  let h := unitStep e 3
  let f := writeCorner e 3 2 v (fun j => j == 1)
  unless cubeRes e == 2000 && outputDen e 3 == h*827392000 &&
      f 0 == h*2+1 && f 1 == h*4-1 && f 2 == h*8+1 do
    throw (IO.userError "Incorrect signed corner or scale")
  let a : Node Unit Unit := .turn () (fun _ => 1) 1
  unless nominalQ e a 0 == -17/40 && nominalQ e a 1 == 1/4 do
    throw (IO.userError "Incorrect low turn")
  IO.println "Rational corner signs, low turn and common denominator passed."

#eval checkCoordinates
end RationalTubeRegression

namespace ScanAndSweepRegression
open SmallCover SmallCover.Draft SmallCover.Draft.Ray
def squareEdge : Fin 4 → Edge :=
  ![![![0,0],![1,0]], ![![1,0],![1,1]], ![![1,1],![0,1]], ![![0,1],![0,0]]]
def tetra : Fin 4 → Grid.Triple :=
  let o := ![(0:ℚ),0,0]
  let a := ![(1:ℚ),0,0]
  let b := ![(0:ℚ),1,0]
  let c := ![(0:ℚ),0,1]
  ![![o,a,b],![o,b,c],![o,c,a],![a,b,c]]

#eval show IO Unit from do
  unless (Planar.solve (fun _ _ => true) 2 1).val.card == 1 do
    throw (IO.userError "Unexpected cardinality in the geometric regression")
  unless (Planar.tileProgram squareEdge ![0,0] 2 2 1).val.card == 1 do
    throw (IO.userError "Unexpected cardinality in the geometric regression")
  unless (scanProgram tetra 1).val.card == 1 do
    throw (IO.userError "Unexpected cardinality in the geometric regression")
  IO.println "Full marked grid, polygon and tetrahedron passed."
end ScanAndSweepRegression

namespace ShiftRegression
open SmallCover.Draft.Scheme

#eval show IO Unit from do
  let win := purchase (M:=3) (by decide) (fun s => if s.1.val = 2 && s.2.val = 1 then 4 else 9)
  let tie := purchase (M:=3) (by decide) (fun _ => 4)
  unless (shifts 3).length == 9 && win.1.val == 2 && win.2.val == 1 &&
      tie.1.val == 0 && tie.2.val == 0 do
    throw (IO.userError "Shift traversal, winner or tie resolution failed")
  IO.println "All nine shifts, a unique minimum and a nine-way tie passed."
end ShiftRegression
