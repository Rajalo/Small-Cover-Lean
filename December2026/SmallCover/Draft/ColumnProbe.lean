import SmallCover.Draft.Opening

/-! Scan one requested column without enumerating the intervening
integer columns. Filtering the conceptual subdivision commutes with
insertion and normalization, so this computes the exact same bars. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

def here (i : ℤ) (z : Bar) := decide (z.col = i)
def rowAt (i : ℤ) (e : Rect) : List Bar :=
  if e.1.1 ≤ i ∧ i < e.2.1 then [⟨i,e.1.2,e.2.2⟩] else []
def probe (L : List Rect) (i : ℤ) := normalize (L.flatMap (rowAt i))

theorem put_filter (i : ℤ) (L : List Bar) (a : Bar) :
    (put a L).filter (here i) =
      if a.col = i then put a (L.filter (here i)) else L.filter (here i) := by
  induction L generalizing a with
  | nil => by_cases h : a.col = i <;> simp [put,List.filter,here,h]
  | cons b L ih =>
    by_cases m : meet a b
    · have eq := m.1
      rw [put,if_pos m,ih,List.filter_cons]
      by_cases h : a.col = i
      · have hb := eq.symm.trans h
        simp only [here,h,hb,decide_true,ite_true,put,if_pos m]
        simp [merge,h]
      · have hb : b.col ≠ i := fun e => h (eq.trans e)
        simp [here,h,hb,merge]
    rw [put,if_neg m,List.filter_cons,List.filter_cons,ih]
    by_cases h : a.col = i <;> by_cases u : b.col = i <;> simp [here,h,u,put,m]

theorem normalize_filter (i : ℤ) (L : List Bar) :
    (normalize L).filter (here i) = normalize (L.filter (here i)) := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    rw [Bars.normalize,put_filter,ih,List.filter_cons]
    by_cases h : a.col = i <;> simp [here,h,Bars.normalize]

theorem single_row (i : ℤ) (e : Rect) : (verticals e).filter (here i) = rowAt i e := by
  let B := (verticals e).filter (here i)
  let z : Bar := ⟨i,e.1.2,e.2.2⟩
  have spec (x : Bar) : x ∈ B ↔ (e.1.1 ≤ i ∧ i < e.2.1) ∧ z = x := by
    simp only [B,List.mem_filter,verticals,List.mem_map,ints_mem,here,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨u,h,rfl⟩,rfl⟩
      exact ⟨h,rfl⟩
    rintro ⟨u,rfl⟩
    exact ⟨⟨i,u,rfl⟩,rfl⟩
  have nd : B.Nodup := by
    apply List.Nodup.filter
    apply List.Nodup.map (by intro a b h; exact congrArg Bar.col h)
    apply List.Nodup.map (by intro a b h; dsimp at h; omega)
    exact List.nodup_range
  change B = _
  rw [rowAt]
  split
  · rename_i h
    have w := (spec z).mpr ⟨h,rfl⟩
    cases g : B with
    | nil => rw [g] at w; contradiction
    | cons b L =>
      have eq : z = b := ((spec b).mp (g.symm ▸ List.mem_cons_self)).2
      subst b
      rw [g,List.nodup_cons] at nd
      have e : L = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro t ht
        have m : t ∈ B := g.symm ▸ List.mem_cons_of_mem z ht
        exact nd.1 (((spec t).mp m).2.symm ▸ ht)
      rw [e]
  · rename_i h
    exact List.eq_nil_iff_forall_not_mem.mpr (fun x hx => h ((spec x).mp hx).1)

theorem column_filter (L : List Rect) (i : ℤ) :
    (strips L).filter (here i) = probe L i := by
  rw [strips,normalize_filter,List.filter_flatMap]
  simp only [single_row,probe,Function.comp_def]

theorem probe_mem {L : List Rect} {i : ℤ} {z : Bar} :
    z ∈ probe L i ↔ z ∈ strips L ∧ z.col = i := by
  rw [← column_filter,List.mem_filter,here,decide_eq_true_eq]

theorem probe_size (L : List Rect) (i : ℤ) : (probe L i).length ≤ L.length := by
  apply (normalize_size _).trans
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have h : (rowAt i a).length ≤ 1 := by unfold rowAt; split <;> simp
    omega

end SmallCover.Draft.Mesh.Surgery

