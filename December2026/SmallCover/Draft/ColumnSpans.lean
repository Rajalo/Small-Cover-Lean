import SmallCover.Draft.ColumnProbe

/-! Compress all columns containing no cuts. From each possible
left endpoint continue up to the next marked column or the right edge.
The number of output rectangles is independent of coordinate magnitudes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

def stop (l r : ℤ) : List ℤ → ℤ
  | [] => r
  | a::A => if l ≤ a then min a (stop l r A) else stop l r A

def starts (l : ℤ) (A : List ℤ) := l :: A.map (fun x => x+1)
def gaps (A : List ℤ) (e : Rect) :=
  ((starts e.1.1 A).filter fun l => decide (e.1.1 ≤ l ∧ l < stop l e.2.1 A)).map
    fun l => ((l,e.1.2),(stop l e.2.1 A,e.2.2))
def compressed (L : List Rect) (A : List ℤ) := L.flatMap (gaps A)

variable {l r x : ℤ} {A : List ℤ} {e : Rect} {p : Plane} {L : List Rect}

theorem until_next : x < stop l r A ↔ x < r ∧ ∀ a ∈ A, l ≤ a → x < a := by
  induction A with
  | nil => simp [stop]
  | cons a A ih =>
    rw [stop,List.forall_mem_cons]
    split
    · rw [lt_min_iff,ih]; tauto
    · rw [ih]; tauto

theorem latest (h : l ≤ x) (A : List ℤ) :
    ∃ u ∈ starts l A, l ≤ u ∧ u ≤ x ∧ ∀ a ∈ A, u ≤ a → x ≤ a := by
  induction A with
  | nil => exact ⟨l,List.mem_cons_self,le_rfl,h,by simp⟩
  | cons a A ih =>
    obtain ⟨u,m,v,w,g⟩ := ih
    have keep : u ∈ starts l (a::A) := by
      simp only [starts,List.map_cons,List.mem_cons] at m ⊢
      tauto
    by_cases d : u ≤ a ∧ a < x
    · refine ⟨a+1,by simp [starts],by omega,by omega,?_⟩
      intro b hb eb
      rcases List.mem_cons.mp hb with rfl|b'
      · omega
      exact g _ b' (by omega)
    refine ⟨u,keep,v,w,?_⟩
    intro b hb eb
    rcases List.mem_cons.mp hb with rfl|b'
    · omega
    exact g _ b' eb

theorem gap_member :
    p ∈ material (entries (gaps A e)) ↔
      ∃ j : ℤ, e.1.1 ≤ j ∧ j < e.2.1 ∧ j ∉ A ∧ p ∈ full ⟨j,e.1.2,e.2.2⟩ := by
  constructor
  · intro h
    obtain ⟨f,hf,g⟩ := mem_iUnion₂.mp h
    obtain ⟨u,v,rfl⟩ := List.mem_map.mp hf
    obtain ⟨_,a,b⟩ := List.mem_filter.mp v |>.imp_right of_decide_eq_true
    obtain ⟨i,hx,hy,il,ir⟩ := integer_column b g.1
    obtain ⟨c,d⟩ := until_next.mp (show i < stop u e.2.1 A by omega)
    exact ⟨i,a.trans il,c,fun m => lt_irrefl i (d i m il),⟨hx,hy⟩,g.2⟩
  rintro ⟨j,a,b,n,w⟩
  obtain ⟨u,s,l,r,g⟩ := latest a A
  have e1 : j < stop u e.2.1 A :=
    until_next.mpr ⟨b,fun k m v => lt_of_le_of_ne (g k m v) (fun eq => n (eq.symm ▸ m))⟩
  have o : u ∈ (starts e.1.1 A).filter fun x => decide (e.1.1 ≤ x ∧ x < stop x e.2.1 A) :=
    List.mem_filter.mpr ⟨s,decide_eq_true ⟨l,r.trans_lt e1⟩⟩
  have y : (j:ℝ)+1 ≤ stop u e.2.1 A := by exact_mod_cast Int.add_one_le_of_lt e1
  exact mem_iUnion₂.mpr ⟨_,List.mem_map.mpr ⟨u,o,rfl⟩,
    ⟨(Int.cast_le.mpr r).trans w.1.1,w.1.2.trans y⟩,w.2⟩

theorem free_columns :
    material (entries (compressed L A)) =
      unionOf {z ∈ entries (strips L) | z.col ∉ A} := by
  have per (j : ℤ) :
      unionOf {z ∈ entries (strips L) | z.col = j} =
        unionOf (entries (L.flatMap (rowAt j))) := by
    have eq : {z ∈ entries (strips L) | z.col = j} = entries (probe L j) := by
      ext; exact probe_mem.symm
    rw [eq,probe,normalize_area]
  ext p
  constructor
  · intro h
    obtain ⟨f,hf,g⟩ := mem_iUnion₂.mp h
    obtain ⟨e,v,u⟩ := List.mem_flatMap.mp hf
    obtain ⟨j,a,b,n,w⟩ := gap_member.mp (mem_iUnion₂.mpr ⟨f,u,g⟩)
    have z : p ∈ unionOf (entries (L.flatMap (rowAt j))) :=
      mem_iUnion₂.mpr ⟨_,List.mem_flatMap.mpr ⟨e,v,by simp [rowAt,a,b]⟩,w⟩
    rw [← per] at z
    obtain ⟨x,⟨hx,eq⟩,t⟩ := mem_iUnion₂.mp z
    exact mem_iUnion₂.mpr ⟨x,⟨hx,eq.symm ▸ n⟩,t⟩
  intro h
  obtain ⟨x,⟨hx,n⟩,t⟩ := mem_iUnion₂.mp h
  have z : p ∈ unionOf (entries (L.flatMap (rowAt x.col))) :=
    (per x.col).subset (mem_iUnion₂.mpr ⟨x,⟨hx,rfl⟩,t⟩)
  obtain ⟨f,hf,g⟩ := mem_iUnion₂.mp z
  obtain ⟨e,v,u⟩ := List.mem_flatMap.mp hf
  unfold rowAt at u
  split at u
  · rename_i b
    obtain rfl := List.mem_singleton.mp u
    obtain ⟨q,hq,w⟩ := mem_iUnion₂.mp (gap_member.mpr ⟨_,b.1,b.2,n,g⟩)
    exact mem_iUnion₂.mpr ⟨q,List.mem_flatMap.mpr ⟨e,v,hq⟩,w⟩
  contradiction

theorem compressed_size (L : List Rect) (A : List ℤ) :
    (compressed L A).length ≤ L.length*(A.length+1) := by
  unfold compressed
  induction L with
  | nil => simp
  | cons e L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,add_comm]
    apply Nat.add_le_add ih
    unfold gaps
    rw [List.length_map]
    exact (List.length_filter_le ..).trans (by simp [starts])

end SmallCover.Draft.Mesh.Surgery
