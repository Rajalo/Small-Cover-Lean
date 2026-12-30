import SmallCover.Draft.Bisect

/-! Use at most six coordinate cuts for a box and one further cut for a shared interface. Include both clipping and shell extraction in the single-plane operation count. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Stars Grid Set
namespace Cutter
variable (C : Cutter) (D : Surface)
theorem six_cost (h : C.ok D) (l : List Step) (hl : l.length ≤ 6) :
    C.time D l ≤ l.length*(C.factor * sortCost D.n) ∧
    C.space D l ≤ D.n + l.length*(2*(C.growth * D.n)) := by
  induction l using List.reverseRecOn with
  | nil => simp [time,space]
  | append_singleton r p ih =>
    simp only [List.length_append,List.length_singleton] at hl ⊢
    have le : r.length ≤ 6 := by omega
    obtain ⟨a,b⟩ := ih le
    obtain ⟨_,x,y,z⟩ := C.one_step D r h le p.1
    constructor
    · rw [time_last,add_mul,one_mul]
      exact Nat.add_le_add a y
    have v := C.space_last D r p
    have w := x p.2
    rw [add_mul,one_mul]
    omega

theorem six_size (h : C.ok D) (l : List Step) (hl : l.length ≤ 6) :
    (C.trim D l).n ≤ C.growth*D.n := by
  apply (C.trim_size D l h).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

end Cutter

def boxCuts (a c : Coord) : List Step :=
  [((0,a 0),true),((0,c 0),false),((1,a 1),true),((1,c 1),false),
    ((2,a 2),true),((2,c 2),false)]
theorem box_rule (M : Set Space) (a c : Coord) (x : Space) :
    x ∈ keep M (boxCuts a c) ↔ x ∈ M ∧ ∀ j, (a j:ℝ) < x j ∧ x j < c j := by
  simp [keep,boxCuts,half,Fin.forall_fin_succ,and_assoc]

def next (a : Coord) (i : Fin 3) : Coord := fun j => if j = i then a j+1 else a j
def upper (a : Coord) : Coord := fun j => a j+1
def voxel (C : Cutter) (D : Surface) (a : Coord) := C.trim D (boxCuts a (upper a))
def pair (C : Cutter) (D : Surface) (a : Coord) (i : Fin 3) :=
  C.trim D (boxCuts a (upper (next a i)))
def seam (a : Coord) (i : Fin 3) : Blade := (i,a i+1)
def sectionAt (C : Cutter) (D : Surface) (a : Coord) (i : Fin 3) :=
  C.cut (pair C D a i) (seam a i)

variable {C : Cutter} {D : Surface}
theorem voxel_set (h : C.ok D) (a : Coord) :
    (voxel C D a).material = D.material ∩ win 0 a := by
  unfold voxel
  rw [C.trim_shape D _ h]
  ext x
  simp [box_rule,upper,win]

theorem voxel_table (h : C.ok D) (a : Coord) :
    let V := voxel C D a
    (V.table.card ≤ 5*(C.growth*D.n)) ∧
    (∀ v, v ∈ V.table ↔ ∃ A ∈ rooms (D.material ∩ win 0 a), Minimum A v) ∧
    (∀ A ∈ rooms (D.material ∩ win 0 a), ∃! v, v ∈ V.table ∧ Minimum A v) := by
  intro V
  rw [← voxel_set h]
  refine ⟨V.table_size.trans (Nat.mul_le_mul_left 5 (C.six_size D h _ le_rfl)),fun v => V.name_exact,?_⟩
  intro A hA
  obtain ⟨i,p,rfl⟩ := V.parts.surjOn hA
  exact ⟨_,⟨Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,rfl⟩,
    V.name_min i⟩,fun _ g => min_unique g.2 (V.name_min i)⟩

end SmallCover.Draft.Clip
