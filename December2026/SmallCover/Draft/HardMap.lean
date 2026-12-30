import SmallCover.Draft.HardJobs
import SmallCover.Draft.RimRead

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Rim
variable (s : Mode) (t : Task) (E : List (Fin m × Fin m)) (hk : 2 ≤ k)

/-- The same public bound is used in both modes. Only the first
mode needs the original mesh density. -/
def radius (m k : ℕ) := 8 * coordinateBound (max m 4) k

def drawing (s : Mode) (E : List (Fin m × Fin m)) (k : ℕ) :=
  match s with
  | .connected => reduceGraph E k
  | .disco => reduceSimple E k

theorem radius_ge : coordinateBound (max m 4) k ≤ radius m k := by
  have h : 0 ≤ coordinateBound (max m 4) k := by
    unfold coordinateBound radiusBound span len
    positivity
  unfold radius
  omega

include hk in
theorem grid : Rim.Grid (drawing s E k).faces (radius m k) := by
  have a := graph_suitable E hk
  cases s with
  | connected =>
    refine ⟨a.pos,a.sep,fun e he => ?_⟩
    have b := (emitted_coordinates E hk he).2
    have g := radius_ge (k:=k) (m:=m)
    simp only [withinBox,squareHull] at b ⊢
    omega
  | disco =>
    obtain ⟨sp,eq⟩ := strips_correct a.pos a.sep
    have tr := build_tree sp (eq.symm ▸ a.con)
    obtain ⟨_,p,n⟩ := layout_valid sp.toValid tr.fin
    unfold drawing reduceSimple
    refine ⟨?_,?_,fun _ he => (simple_coordinates E hk he).2⟩
    · rw [simple_faces]; exact p
    · rw [simple_faces]; exact n

def instanceOf (s : Mode) (E : List (Fin m × Fin m)) (hk : 2 ≤ k) :=
  pack (drawing s E k) (grid s E hk)

theorem recover : Rim.decode (instanceOf s E hk) = (drawing s E k).region := reconstruct _

include hk in
theorem wellformed : 0 < (drawing s E k).denominator ∧
    domainFor s (drawing s E k).region ∧
    (∀ p ∈ (drawing s E k).region, ∀ q ∈ (drawing s E k).region,
      dist p q ≤ 160*(k:ℝ)+44) := by
  cases s with
  | connected =>
    obtain ⟨p,_,h,_⟩ := executable_reduction E hk
    exact ⟨p,h,fun _ a _ b => compiler_diameter E hk a b⟩
  | disco =>
    obtain ⟨p,_,_,h,_⟩ := simple_reduction E hk
    exact ⟨p,h,fun _ a _ b => simple_diameter E hk a b⟩

theorem stated_budget : (drawing s E k).budget = (blocks k).card := by
  cases s <;> exact compiler_budget E.toFinset k

def validInput (s : Mode) (b : Outline) :=
  Honest b (Rim.decode b) ∧ domainFor s (Rim.decode b) ∧ (s = .disco → b.loops.length = 1)

theorem legal : validInput s (instanceOf s E hk) := by
  rw [validInput,recover]
  obtain ⟨p,h,_⟩ := wellformed s E hk
  refine ⟨honest _ p,h,?_⟩
  rintro rfl
  exact unique_loop _ p h

theorem iff_clique (prior : needsPrior s t) :
    yes s t (Rim.decode (instanceOf s E hk)) (countBlocks k) ↔ finiteClique E.toFinset k := by
  rw [recover,countBlocks_eq,← stated_budget s E]
  cases s with
  | connected =>
    obtain ⟨_,_,poly,eq,b⟩ := executable_reduction E hk
    constructor
    · rintro ⟨l,le,w⟩
      exact b.mp ⟨_,le,relaxed w⟩
    intro h
    obtain ⟨l,le,u⟩ := eq.mpr h
    exact weakening le (route t prior poly u)
  | disco =>
    obtain ⟨_,_,_,_,_,a,b⟩ := simple_reduction E hk
    constructor
    · rintro ⟨l,le,w⟩
      exact b.mp ⟨_,le,relaxed w⟩
    intro h
    obtain ⟨l,le,u⟩ := a.mpr h
    exact weakening le (drop_empty t u)

theorem reduction (prior : needsPrior s t) :
    let b := instanceOf s E hk
    validInput s b ∧
    (∀ p ∈ Rim.decode b, ∀ q ∈ Rim.decode b, dist p q ≤ 160*(k:ℝ)+44) ∧
    0 < countBlocks k ∧ countBlocks k ≤ (120*k+41)^2 ∧
    (yes s t (Rim.decode b) (countBlocks k) ↔ finiteClique E.toFinset k) := by
  intro b
  refine ⟨legal s E hk,?_,?_,?_,iff_clique s t E hk prior⟩
  · rw [show b = instanceOf s E hk by rfl,recover]
    exact (wellformed s E hk).2.2
  · rw [countBlocks_eq]
    exact budget_pos (by omega)
  · rw [countBlocks_eq]
    exact budget k

end SmallCover.Draft.Mesh.Hardness

