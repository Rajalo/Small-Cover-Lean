import SmallCover.Draft.BarSearch

/-! The recursion is bounded by the number of strips. Each successful
step attaches exactly one new strip. The output records the strips and
the connecting rectangles in the same format as the input drawing. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


def attachAll (F : List Bar) : ℕ → List Bar → List Addr → List Addr
  | 0, _, D => D
  | n+1, V, D =>
    match nextBar F V V with
    | none => D
    | some (a,b) => attachAll F n (b::V) (site a b::D)

def bridges (F : List Bar) :=
  match F with
  | [] => []
  | a :: L => attachAll F L.length [a] []

variable {F V : List Bar} {D : List Addr} {n : ℕ}

theorem attach_size (F : List Bar) (n : ℕ) (V : List Bar) (D : List Addr) :
    (attachAll F n V D).length ≤ D.length + n := by
  induction n generalizing V D with
  | zero => simp [attachAll]
  | succ n ih =>
    rw [attachAll]
    split
    · omega
    · rename_i a b _
      have g := ih (b::V) (site a b::D)
      rw [List.length_cons] at g
      exact g.trans (by omega)

theorem bridges_size (F : List Bar) : (bridges F).length ≤ F.length := by
  cases F with
  | nil => exact le_rfl
  | cons a L =>
    have g := attach_size (a::L) L.length [a] []
    rw [List.length_nil,zero_add] at g
    exact g.trans (by simp)

theorem attach_correct (h : Split (entries F)) (con : IsConnected (unionOf (entries F)))
    (sub : entries V ⊆ entries F) (t : Tree (entries V) (entries D))
    (budget : (entries F).ncard ≤ (entries V).ncard + n) :
    Tree (entries F) (entries (attachAll F n V D)) := by
  induction n generalizing V D with
  | zero =>
    have eq : entries V = entries F := by
      by_contra ne
      have := ncard_lt_ncard (ssubset_of_subset_of_ne sub ne) h.fin
      omega
    rw [attachAll,← eq]
    exact t
  | succ n ih =>
    rw [attachAll]
    split
    · rename_i fail
      rw [← no_missing h con sub t.active fail]
      exact t
    · rename_i a b hit
      obtain ⟨ha,hb,away,g⟩ := next_some hit
      have grow := extend_tree (V:=entries V) h sub t ha hb away g
      have bigger : entries (b::V) ⊆ entries F := by
        rw [head_entries]; exact insert_subset hb sub
      apply ih bigger
      · rw [head_entries,head_entries]
        exact grow
      · rw [head_entries,ncard_insert_of_not_mem (show b ∉ entries V from away) (h.fin.subset sub)]
        omega

theorem build_tree (h : Split (entries F)) (con : IsConnected (unionOf (entries F))) :
    Tree (entries F) (entries (bridges F)) := by
  cases F with
  | nil =>
    have eq : unionOf (entries ([] : List Bar)) = ∅ := by simp [unionOf,entries_empty]
    rw [eq] at con
    exact False.elim (not_nonempty_empty con.1)
  | cons a L =>
    have va : a ∈ entries (a::L) := List.mem_cons_self
    have eq : entries [a] = {a} := by simp only [head_entries,entries_empty,insert_empty_eq]
    apply attach_correct h con
    · rw [eq]; exact singleton_subset_iff.mpr va
    · rw [eq,entries_empty]; exact seed (h.pos _ va)
    · rw [eq,ncard_singleton]
      exact (entries_card (a::L)).trans (by simp [Nat.add_comm])

def lay (F : List Bar) := F.map rib ++ (bridges F).map link

theorem lay_entries (F : List Bar) :
    entries (lay F) = layout (entries F) (entries (bridges F)) := by
  ext p
  simp only [lay,entries,List.mem_append,List.mem_map,layout,mem_union,mem_image,mem_setOf_eq]

def simplify (d : Drawing) : Drawing :=
  ⟨d.budget,8*d.denominator,lay (strips d.faces)⟩

theorem simple_faces (d : Drawing) :
    entries (simplify d).faces = layout (entries (strips d.faces))
      (entries (bridges (strips d.faces))) := lay_entries _

end SmallCover.Draft.Mesh.Bars
