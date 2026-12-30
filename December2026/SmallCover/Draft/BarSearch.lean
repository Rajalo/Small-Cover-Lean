import SmallCover.Draft.BarNormalize

/-! Executable bridge selection. The search scans the active bars and
then the full list. A failure certifies that all bars are active. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {U V F : List Bar} {a b : Bar}

def site (a b : Bar) : Addr := (max a.col b.col,max a.bot b.bot)

theorem move_site {s : Addr} (g : spans a b s) : spans a b (site a b) := by
  simp only [spans,socket] at g
  simp only [spans,socket,site]
  omega

def nextOK (V : List Bar) (a b : Bar) := b ∉ V ∧ spans a b (site a b)
instance (V : List Bar) (a b : Bar) : Decidable (nextOK V a b) := by
  unfold nextOK spans socket
  infer_instance

def nextBar (F V : List Bar) : List Bar → Option (Bar × Bar)
  | [] => none
  | a :: U =>
    match F.find? (fun b => decide (nextOK V a b)) with
    | none => nextBar F V U
    | some b => some (a,b)

theorem next_some (hit : nextBar F V U = some (a,b)) :
    a ∈ U ∧ b ∈ F ∧ nextOK V a b := by
  induction U with
  | nil => simp [nextBar] at hit
  | cons t U ih =>
    rw [nextBar] at hit
    split at hit
    · obtain ⟨p,q,g⟩ := ih hit
      exact ⟨List.mem_cons_of_mem _ p,q,g⟩
    · rename_i w g
      simp only [Option.some.injEq,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl⟩ := hit
      have yes := List.find?_some g
      exact ⟨List.mem_cons_self,List.mem_of_find?_eq_some g,of_decide_eq_true yes⟩

theorem next_none (hit : nextBar F V U = none) (va : a ∈ U) (vb : b ∈ F) :
    ¬nextOK V a b := by
  induction U with
  | nil => contradiction
  | cons t U ih =>
    rw [nextBar] at hit
    split at hit
    · rename_i g
      rcases List.mem_cons.mp va with rfl|u
      · exact fun h => List.find?_eq_none.mp g b vb (decide_eq_true h)
      exact ih hit u
    · contradiction

theorem no_missing (h : Split (entries F)) (con : IsConnected (unionOf (entries F)))
    (sub : entries V ⊆ entries F) (ne : (entries V).Nonempty)
    (fail : nextBar F V V = none) : entries V = entries F := by
  apply Subset.antisymm sub
  intro p hp
  by_contra miss
  obtain ⟨i,hi,j,hj,s,g⟩ := choose_crossing h con sub ne ⟨p,hp,miss⟩
  exact next_none fail hi hj.1 ⟨hj.2,move_site g⟩

end SmallCover.Draft.Mesh.Bars

