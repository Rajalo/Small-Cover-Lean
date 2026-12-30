import SmallCover.Draft.BoxCuts

/-! Every patch of the cutting plane meets an outer shell on each side. The identifier is read from the face-bearing mesh and agrees with every independent clipping of the same voxel. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
namespace Surface
variable (V : Surface) {S : Set Space} {a : Coord}
theorem part_within (shape : V.material = S ∩ win 0 a) (i : V.Id) :
    V.part i ⊆ win 0 a := by
  have cap : closure V.material ⊆ box (fun j => (a j:ℝ)) 1 := by
    apply closure_minimal _ (box_closed _ _)
    rw [shape]
    intro x hx j
    exact ⟨(hx.2 j).1.le,by simpa using (hx.2 j).2.le⟩
  have e : frontier (V.C.inn i) ⊆ closure V.material := by
    intro y hy
    have u : y ∈ ⋃ r, frontier (V.C.inn r) := mem_iUnion.mpr ⟨i,hy⟩
    rw [V.walls] at u
    exact u.1
  intro x hx j
  have w : x ∈ V.C.inn i := V.C.diagram.yes i hx
  obtain ⟨y,g,z,t,f,_⟩ := frontier_ends (V.C.inside i) (V.co i) ⟨_,w⟩ j
  exact ⟨(cap (e g) j).1.trans_lt (f x w).1,by simpa using (f x w).2.trans_le (cap (e t) j).2⟩

theorem patch_label (op : IsOpen S) (shape : V.material = S ∩ win 0 a)
    (i : V.Id) {X : Set Space} (p : X.Nonempty) (m : X ⊆ S)
    (f : X ⊆ frontier (V.C.inn i)) :
    V.part i ∈ rooms (S ∩ win 0 a) ∧ Minimum (V.part i) (V.name i) ∧
      X ⊆ closure (V.part i) := by
  have u := f.trans (V.C.rim_limits (s:=i))
  obtain ⟨x,hx⟩ := p
  obtain ⟨y,hy,wy⟩ := mem_closure_iff.mp (u hx) _ op (m hx)
  have g : y ∈ V.material := shape.symm.subset ⟨hy,V.part_within shape i wy⟩
  exact ⟨shape ▸ V.C.material_room V.op V.free_eq _ wy g,V.name_min i,u⟩
end Surface

variable {C : Cutter} {D : Surface} (h : C.ok D) (a : Coord) (i : Fin 3)
def sideAt (u : Bool) := if u then next a i else a
def strip (a : Coord) (i : Fin 3) :=
  {x : Space | x i = (a i:ℝ)+1 ∧ ∀ j, j ≠ i → (a j:ℝ) < x j ∧ x j < a j + 1}

include h in
theorem pair_rule (x : Space) :
    x ∈ (pair C D a i).material ↔ x ∈ D.material ∧
      ∀ j, (a j:ℝ) < x j ∧ x j < (if j = i then (a j:ℝ)+1 else (a j:ℝ)) + 1 := by
  rw [pair,C.trim_shape D _ h,box_rule]
  simp [upper,next]

include h in
theorem paired_side (u : Bool) :
    ((sectionAt C D a i).get u).material = D.material ∩ win 0 (sideAt a i u) := by
  rw [sectionAt,Cut.shape _ (C.trim_valid _ _ h)]
  ext x
  simp only [mem_inter_iff,pair_rule h,half,seam,mem_setOf_eq,Int.cast_add,Int.cast_one,
    win,sideAt,Nat.cast_zero,add_zero]
  cases u <;> simp only [Bool.false_eq_true,↓reduceIte,next,apply_ite,Int.cast_add,Int.cast_one]
  all_goals
    constructor
    · rintro ⟨⟨m,g⟩,e⟩
      refine ⟨m,fun j => ?_⟩
      have v := g j
      by_cases b : j = i
      · subst j; simp at v ⊢; constructor <;> linarith
      simpa [b] using v
    rintro ⟨m,g⟩
    refine ⟨⟨m,fun j => ?_⟩,?_⟩
    · have v := g j
      by_cases b : j = i
      · subst j; simp at v ⊢; constructor <;> linarith
      simpa [b] using v
    have v := g i
    simp at v
    linarith

include h in
theorem paired_caps :
    (⋃ r, (sectionAt C D a i).cap r) = D.material ∩ strip a i := by
  rw [sectionAt,Cut.cover _ (C.trim_valid _ _ h)]
  ext x
  simp only [mem_inter_iff,pair_rule h,plane,seam,strip,mem_setOf_eq,Int.cast_add,Int.cast_one]
  constructor
  · rintro ⟨⟨m,g⟩,v⟩
    exact ⟨m,v,fun j b => by simpa [b] using g j⟩
  rintro ⟨m,v,g⟩
  refine ⟨⟨m,fun j => ?_⟩,v⟩
  by_cases b : j = i
  · subst j; simp [v]
  simpa [b] using g j b

end SmallCover.Draft.Clip
