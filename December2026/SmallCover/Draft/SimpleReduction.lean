import SmallCover.Draft.BarProgram

/-! Executable reduction to a simple polygon for Theorem 27. This
uses a spanning tree of bars in place of first-hit channels. Even the
relaxation to unrestricted closed unit squares has the same answers. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000

open Gadgets
variable {d : Drawing} {m k : ℕ}

structure Suitable (d : Drawing) : Prop where
  scale : 0 < d.denominator
  pos : positive (entries d.faces)
  sep : noOpposite (entries d.faces)
  con : IsConnected (material (entries d.faces))

theorem simplify_correct (h : Suitable d) :
    simple (simplify d).region ∧ (simplify d).region ⊆ d.region ∧
      ∀ L, (HasBoxes 1 (simplify d).region L ↔ HasBoxes 1 d.region L) ∧
        (discoCover 1 (simplify d).region L ↔ HasBoxes 1 d.region L) ∧
        (discoPartition 1 (simplify d).region L ↔ HasBoxes 1 d.region L) := by
  obtain ⟨sp,eq⟩ := strips_correct h.pos h.sep
  have t := build_tree sp (eq.symm ▸ h.con)
  have e : (simplify d).region = unitImage (8*d.denominator)
      (material (layout (entries (strips d.faces)) (entries (bridges (strips d.faces))))) := by
    change unitImage (8*d.denominator) (material (entries (simplify d).faces)) = _
    rw [simple_faces]
  rw [e]
  exact all_budgets h.scale sp t eq

theorem graph_suitable (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    Suitable (reduceGraph input k) := by
  let G := graphOf input.toFinset
  have hm : 4 ≤ max m 4 := by omega
  have hp : 0 < k := by omega
  have net := (network_net G hm hp).body
  have eq : entries (reduceGraph input k).faces =
      thick (blocks k).card '' network G (max m 4) k := compiler_faces ..
  refine ⟨(executable_reduction input hk).1,?_,?_,?_⟩
  · rw [eq]; exact positive_thick _ net.2.1
  · rw [eq]; exact thick_separated _ _
  · rw [eq,← scaled_rectangles (budget_pos hp) net.2.1]
    have g := (network_equivalence hm hp (loopless input.toFinset)).1
    change IsConnected (domain (graphOf input.toFinset) (max m 4) k)
    rw [← g.2]
    exact g.1.closure

def reduceSimple (input : List (Fin m × Fin m)) (k : ℕ) := simplify (reduceGraph input k)

theorem simple_reduction (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    let q := reduceSimple input k
    0 < q.denominator ∧ 0 < q.budget ∧ q.budget ≤ (120*k+41)^2 ∧ simple q.region ∧
    ((∃ L ≤ q.budget, discoCover 1 q.region L) ↔ finiteClique input.toFinset k) ∧
    ((∃ L ≤ q.budget, discoPartition 1 q.region L) ↔ finiteClique input.toFinset k) ∧
    ((∃ L ≤ q.budget, HasBoxes 1 q.region L) ↔ finiteClique input.toFinset k) := by
  obtain ⟨scale,size,_,_,eq⟩ := executable_reduction input hk
  obtain ⟨s,_,all⟩ := simplify_correct (graph_suitable input hk)
  have p : 0 < (reduceGraph input k).budget := by
    rw [reduceGraph,compiler_budget]; exact budget_pos (by omega)
  refine ⟨mul_pos (by decide) scale,p,size,s,?_,?_,?_⟩
  · exact (exists_congr fun L => and_congr_right fun _ => (all L).2.1).trans eq
  · exact (exists_congr fun L => and_congr_right fun _ => (all L).2.2).trans eq
  · exact (exists_congr fun L => and_congr_right fun _ => (all L).1).trans eq

theorem simple_diameter (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    {p q : Plane} (hp : p ∈ (reduceSimple input k).region)
    (hq : q ∈ (reduceSimple input k).region) : dist p q ≤ 160*(k:ℝ)+44 := by
  have sub := (simplify_correct (graph_suitable input hk)).2.1
  exact compiler_diameter input hk (sub hp) (sub hq)

def testSimple (input : List (Fin m × Fin m)) (k : ℕ) (oracle : Drawing → ℕ → ℕ) : Bool :=
  let q := reduceSimple input k
  decide (oracle q (2*q.budget) ≤ q.budget)

theorem simple_oracle (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    (oracle : Drawing → ℕ → ℕ)
    (ok : ∀ d : Drawing, simple d.region → 0 < d.budget →
      let count := oracle d (2*d.budget)
      HasBoxes 1 d.region count ∧ ∀ L, discoPartition 1 d.region L →
        (count:ℝ) ≤ (1+1/(2*d.budget:ℝ))*L) :
    testSimple input k oracle = true ↔ finiteClique input.toFinset k := by
  let q := reduceSimple input k
  obtain ⟨_,pos,_,simpleQ,_,yes,no⟩ := simple_reduction input hk
  obtain ⟨feas,cost⟩ := ok q simpleQ pos
  rw [testSimple,decide_eq_true_eq]
  constructor
  · exact fun g => no.mp ⟨_,g,feas⟩
  intro h
  obtain ⟨L,hL,s⟩ := yes.mpr h
  by_contra bad
  have lt : q.budget < oracle q (2*q.budget) := lt_of_not_ge bad
  exact bad ((exact_side_decision pos (hL.trans lt.le) (cost L s)).mpr hL)

end SmallCover.Draft.Mesh.Bars

