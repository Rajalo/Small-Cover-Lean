import SmallCover.Draft.BarInsert

/-! Correctness of the executable decomposition. A merging step
neither adds material nor deletes it. All resulting heights are inherited
from the input. The operation works even with repeated rectangles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {A : Type} {L : List Bar} {faces : List Rect}

theorem entries_card [DecidableEq A] (L : List A) : (entries L).ncard ≤ L.length := by
  have fin : (entries L).Finite := List.finite_toSet L
  have same : fin.toFinset = L.toFinset := by ext; simp [entries]
  rw [ncard_eq_toFinset_card _ fin,same]
  exact L.toFinset_card_le

theorem union_cons (x : Bar) (L : List Bar) :
    unionOf (entries (x::L)) = full x ∪ unionOf (entries L) := by
  rw [head_entries,unionOf,biUnion_insert]
  rfl

theorem put_area (a : Bar) (L : List Bar) :
    unionOf (entries (put a L)) = full a ∪ unionOf (entries L) := by
  induction L generalizing a with
  | nil => rw [put,union_cons]
  | cons b L ih =>
    rw [put,union_cons]
    split
    · rename_i e
      rw [ih,← merge_full e.1 e.2.1,union_assoc]
    · rw [union_cons,ih,union_left_comm]

theorem normalize_area (L : List Bar) :
    unionOf (entries (normalize L)) = unionOf (entries L) := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [normalize,put_area,ih,union_cons]

theorem normalize_split (h : Valid (entries L)) : Split (entries (normalize L)) := by
  have p : ∀ a ∈ normalize L, a.bot < a.top := by
    apply normalize_all (fun a => a.bot < a.top) _ h.pos
    exact fun _ _ _ g _ => lt_of_le_of_lt (min_le_left ..) (g.trans_le (le_max_left ..))
  have levels (a : Bar) (ha : a ∈ normalize L) : ∀ z ∈ L, a.bot ≠ z.top := by
    intro z hz
    exact normalize_all (fun b => b.bot ≠ z.top) (fun _ _ _ u v => by
      simp only [merge,min_def];split <;> assumption) (fun b hb => h.sep b hb z hz) a ha
  refine ⟨⟨List.finite_toSet _,p,?_⟩,?_⟩
  · intro a ha
    apply normalize_all (fun b => a.bot ≠ b.top) _ (levels a ha)
    intro x y _ u v
    simp only [merge,max_def];split <;> assumption
  · intro a ha b hb g t
    exact pairs_equal (normalized_pairs L) ha hb ⟨g,t,(p a ha).le,(p b hb).le⟩

def verticals (e : Rect) := (ints e.1.1 e.2.1).map fun i => Bar.mk i e.1.2 e.2.2
def strips (faces : List Rect) := normalize (faces.flatMap verticals)

theorem scan_raw (f : List Rect) :
    entries (f.flatMap verticals) = raw (entries f) := by
  ext a
  simp only [entries,mem_setOf_eq,List.mem_flatMap,verticals,List.mem_map,ints_mem,
    raw,mem_iUnion,exists_prop,mem_image,mem_Icc]
  exact exists_congr fun e => and_congr_right fun _ => exists_congr fun _ =>
    and_congr (by omega) Iff.rfl

theorem strips_correct (pos : positive (entries faces)) (sep : noOpposite (entries faces)) :
    Split (entries (strips faces)) ∧ unionOf (entries (strips faces)) = material (entries faces) := by
  obtain ⟨valid,un⟩ := raw_spec (List.finite_toSet faces) pos sep
  unfold strips
  rw [normalize_area,scan_raw]
  exact ⟨normalize_split (by rwa [scan_raw]),un⟩

end SmallCover.Draft.Mesh.Bars


