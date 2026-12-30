import SmallCover.Draft.BarRim

/-! Split integer rectangles into unit-width bars. In each column we
merge touching intervals. The bottom and top levels of the resulting
bars are inherited from the input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


structure Bar where
  col : ℤ
  bot : ℤ
  top : ℤ
  deriving DecidableEq, Repr

def full (a : Bar) := plate a.col (a.col + (1:ℝ)) a.bot a.top
def unionOf (F : Set Bar) := ⋃ a ∈ F, full a

def raw (S : Set Rect) :=
  ⋃ e ∈ S, (fun i => Bar.mk i e.1.2 e.2.2) '' Icc e.1.1 (e.2.1 - 1)

def overlap (a b : Bar) := a.bot ≤ b.top ∧ b.bot ≤ a.top
def merge (a b : Bar) : Bar := ⟨a.col,min a.bot b.bot,max a.top b.top⟩

variable {S : Set Rect} {F : Set Bar} {a b : Bar} {P : Set Plane}

structure Valid (F : Set Bar) : Prop where
  fin : F.Finite
  pos : ∀ a ∈ F, a.bot < a.top
  sep : ∀ a ∈ F, ∀ b ∈ F, a.bot ≠ b.top

structure Split (F : Set Bar) : Prop extends Valid F where
  gap : ∀ a ∈ F, ∀ b ∈ F, a.col = b.col → overlap a b → a = b

theorem raw_spec (fin : S.Finite) (pos : positive S) (sep : noOpposite S) :
    Valid (raw S) ∧ unionOf (raw S) = material S := by
  have mem (a : Bar) : a ∈ raw S ↔ ∃ e ∈ S, ∃ i ∈ Icc e.1.1 (e.2.1-1),
      Bar.mk i e.1.2 e.2.2 = a := by simp only [raw,mem_iUnion,exists_prop,mem_image]
  constructor
  · refine ⟨fin.biUnion (fun e _ => (finite_Icc _ _).image _),?_,?_⟩
    · intro z hz
      obtain ⟨e,he,_,_,rfl⟩ := (mem z).mp hz
      exact (pos _ he).2
    · intro z hz y hy
      obtain ⟨e,he,_,_,rfl⟩ := (mem z).mp hz
      obtain ⟨f,hf,_,_,rfl⟩ := (mem y).mp hy
      exact (sep _ he _ hf).2
  ext p
  constructor
  · intro hp
    obtain ⟨z,hz,g⟩ := mem_iUnion₂.mp hp
    obtain ⟨e,he,i,h,rfl⟩ := (mem z).mp hz
    have r : (i:ℝ)+1 ≤ e.2.1 := by exact_mod_cast (show i+1 ≤ e.2.1 by have := h.2; omega)
    exact mem_iUnion₂.mpr ⟨e,he,⟨(Int.cast_le.mpr h.1).trans g.1.1,g.1.2.trans r⟩,g.2⟩
  intro hp
  obtain ⟨e,he,g⟩ := mem_iUnion₂.mp hp
  obtain ⟨i,x,y,l,r⟩ := integer_column (pos e he).1 g.1
  exact mem_iUnion₂.mpr ⟨_,(mem _).mpr ⟨e,he,i,⟨l,by omega⟩,rfl⟩,⟨x,y⟩,g.2⟩

theorem merge_full (same : a.col = b.col) (hit : overlap a b) :
    full a ∪ full b = full (merge a b) := by
  simp only [full,plate,merge,same,Int.cast_min,Int.cast_max]
  rw [← prod_union,Icc_union_Icc' (Int.cast_le.mpr hit.2) (Int.cast_le.mpr hit.1)]

def joined (F : Set Bar) (a b : Bar) := insert (merge a b) ((F \ {a}) \ {b})

theorem combine (va : a ∈ F) (vb : b ∈ F) (same : a.col = b.col) (hit : overlap a b) :
    unionOf (joined F a b) = unionOf F := by
  ext p
  simp only [unionOf,mem_iUnion,exists_prop,joined,mem_insert_iff,mem_diff,mem_singleton_iff]
  constructor
  · rintro ⟨z,rfl|h,g⟩
    · rw [← merge_full same hit] at g
      exact g.elim (fun w => ⟨_,va,w⟩) (fun w => ⟨_,vb,w⟩)
    exact ⟨_,h.1.1,g⟩
  rintro ⟨z,h,g⟩
  by_cases e : z = a ∨ z = b
  · refine ⟨_,.inl rfl,?_⟩
    rw [← merge_full same hit]
    exact e.elim (fun eq => .inl (eq ▸ g)) (fun eq => .inr (eq ▸ g))
  · exact ⟨z,.inr ⟨⟨h,fun u => e (.inl u)⟩,fun u => e (.inr u)⟩,g⟩

theorem combine_valid (h : Valid F) (va : a ∈ F) (vb : b ∈ F) :
    Valid (joined F a b) := by
  have sub (z : Bar) (hz : z ∈ joined F a b) : z = merge a b ∨ z ∈ F :=
    (mem_insert_iff.mp hz).imp id (fun m => m.1.1)
  refine ⟨((h.fin.diff).diff).insert _,?_,?_⟩
  · intro z hz
    rcases sub z hz with rfl|e
    · exact lt_of_le_of_lt (min_le_left ..) ((h.pos a va).trans_le (le_max_left ..))
    exact h.pos _ e
  intro x hx y hy
  have ne := h.sep
  rcases sub x hx with rfl|u <;> rcases sub y hy with rfl|v
  · simp only [merge]; have := h.pos a va; omega
  · simp only [merge]; have := ne a va y v; have := ne b vb y v; omega
  · simp only [merge]; have := ne x u a va; have := ne x u b vb; omega
  exact ne x u y v

theorem bars_exist (fin : S.Finite) (pos : positive S) (sep : noOpposite S) :
    ∃ F, Split F ∧ unionOf F = material S ∧ F.ncard ≤ (raw S).ncard := by
  obtain ⟨h,e⟩ := raw_spec fin pos sep
  let ok := fun n => ∃ F, Valid F ∧ unionOf F = material S ∧ F.ncard = n
  have ex : ∃ n, ok n := ⟨_,_,h,e,rfl⟩
  obtain ⟨F,g,u,m⟩ := Nat.find_spec ex
  refine ⟨F,⟨g,?_⟩,u,m.le.trans (Nat.find_min' ex ⟨_,h,e,rfl⟩)⟩
  intro a va b vb same hit
  by_contra ne
  have le : Nat.find ex ≤ (joined F a b).ncard :=
    Nat.find_min' ex ⟨_,combine_valid g va vb,(combine va vb same hit).trans u,rfl⟩
  have v : b ∈ F \ {a} := ⟨vb,Ne.symm ne⟩
  have a1 := ncard_diff_singleton_add_one va g.fin
  have a2 := ncard_diff_singleton_add_one v g.fin.diff
  have bound : (joined F a b).ncard ≤ ((F \ {a}) \ {b}).ncard + 1 := ncard_insert_le .. 
  omega

end SmallCover.Draft.Mesh.Bars
