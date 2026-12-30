import SmallCover.Draft.ColumnSpans

/-! Recover the exact upper endpoint in each marked column, including
when several distinct holes start in the same column. Retain all
unaffected bars there, and use compressed spans everywhere else. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {n : ℕ} {L : List Rect} {a b : Fin n → ℤ} {D : Cycles n}

def hitHeight (L : List Rect) (x y : ℤ) :=
  match (probe L x).find? (fun z => decide (z.bot = y)) with
  | some z => z.top
  | none => y

def markedBars (L : List Rect) (a : Fin n → ℤ) :=
  (List.ofFn a).flatMap (probe L)
def keepBars (L : List Rect) (a b : Fin n → ℤ) :=
  (markedBars L a).filter fun z => decide ((z.col,z.bot) ∉ List.ofFn (fun i => (a i,b i)))
def barRect (z : Bar) : Rect := ((z.col,z.bot),(z.col+1,z.top))
def fixedFaces (L : List Rect) (a b : Fin n → ℤ) :=
  compressed L (List.ofFn a) ++ (keepBars L a b).map barRect

structure Ready (L : List Rect) (a b : Fin n → ℤ) (D : Cycles n) : Prop where
  mat : D.P = material (entries L)
  col : D.a = a
  base : ∀ i, (D.bar i).bot = b i
  list : D.F = entries (strips L)

theorem Marked.ready (M : Marked L a b) : ∃ D, Ready L a b D := by
  obtain ⟨G,u,v,w,x⟩ := M.prepared
  exact ⟨G,u,v,fun i => Int.cast_injective (congrFun w i),x⟩

namespace Ready
variable (h : Ready L a b D)
include h

theorem col_eq (i : Fin n) : (D.bar i).col = a i := congrFun h.col i

theorem match_bar {z : Bar} (hz : z ∈ D.F) (i : Fin n)
    (x : z.col = a i) (y : z.bot = b i) : z = D.bar i := by
  apply D.subd.gap z hz _ (D.present i) (x.trans (h.col_eq i).symm)
  have w := D.subd.pos z hz
  have v := D.subd.pos _ (D.present i)
  have e := h.base i
  unfold overlap
  omega

theorem scanned (i : Fin n) : hitHeight L (a i) (b i) = (D.bar i).top := by
  rw [hitHeight]
  split
  · rename_i z g
    obtain ⟨hz,x⟩ := probe_mem.mp (List.mem_of_find?_eq_some g)
    have v : z ∈ D.F := h.list.symm ▸ (show z ∈ entries (strips L) from hz)
    have j := List.find?_some g
    rw [h.match_bar v i x (of_decide_eq_true j)]
  · rename_i g
    have u : D.bar i ∈ probe L (a i) :=
      probe_mem.mpr ⟨h.list.subset (D.present i),h.col_eq i⟩
    exact False.elim (List.find?_eq_none.mp g _ u (decide_eq_true (h.base i)))

theorem kept {z : Bar} :
    z ∈ keepBars L a b ↔ z ∈ D.F ∧ z.col ∈ List.ofFn a ∧ z ∉ range D.bar := by
  simp only [keepBars,List.mem_filter,markedBars,List.mem_flatMap,probe_mem,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨x,u,v,rfl⟩,g⟩
    refine ⟨h.list.symm.subset v,u,?_⟩
    rintro ⟨i,rfl⟩
    exact g (List.mem_ofFn.mpr ⟨i,Prod.ext (h.col_eq i).symm (h.base i).symm⟩)
  rintro ⟨v,u,g⟩
  refine ⟨⟨z.col,u,h.list.subset v,rfl⟩,?_⟩
  intro w
  obtain ⟨i,t⟩ := List.mem_ofFn.mp w
  exact g ⟨i,(h.match_bar v i (congrArg Prod.fst t.symm) (congrArg Prod.snd t.symm)).symm⟩

theorem unmarked :
    material (entries (fixedFaces L a b)) = unionOf (D.F \ range D.bar) := by
  have rect_eq (z : Bar) : box (barRect z) = full z := by
    simp only [barRect,box,full,plate,Int.cast_add,Int.cast_one]
  have e : entries (fixedFaces L a b) =
      entries (compressed L (List.ofFn a)) ∪ barRect '' entries (keepBars L a b) := by
    ext q; simp [fixedFaces,entries]
  rw [e,material_union,free_columns,← h.list]
  ext p
  constructor
  · rintro (w|w)
    · obtain ⟨z,⟨u,v⟩,m⟩ := mem_iUnion₂.mp w
      refine mem_iUnion₂.mpr ⟨z,⟨u,?_⟩,m⟩
      rintro ⟨i,rfl⟩
      exact v (List.mem_ofFn.mpr ⟨i,(h.col_eq i).symm⟩)
    obtain ⟨_,⟨z,u,rfl⟩,v⟩ := mem_iUnion₂.mp w
    obtain ⟨r,_,s⟩ := h.kept.mp u
    exact mem_iUnion₂.mpr ⟨z,⟨r,s⟩,(rect_eq z).subset v⟩
  intro w
  obtain ⟨z,⟨u,v⟩,m⟩ := mem_iUnion₂.mp w
  by_cases c : z.col ∈ List.ofFn a
  · exact .inr (mem_iUnion₂.mpr ⟨barRect z,mem_image_of_mem _ (h.kept.mpr ⟨u,c,v⟩),
      (rect_eq z).symm.subset m⟩)
  exact .inl (mem_iUnion₂.mpr ⟨z,⟨u,c⟩,m⟩)

end Ready

end SmallCover.Draft.Mesh.Surgery

