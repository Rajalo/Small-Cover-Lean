import SmallCover.Draft.FacetPrograms
import SmallCover.Draft.Planar

/-! Direct queries on polygon edges. The third barycentric vertex repeats the first endpoint. No triangulation or list of sign patches is needed. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Grid Planar
abbrev Edge := Fin 2 → Fin 2 → ℚ
def liftEnd (p : Fin 2 → ℚ) : Fin 3 → ℚ := ![p 0,p 1,0]
def flat (e : Edge) : Triple := ![liftEnd (e 0),liftEnd (e 1),liftEnd (e 0)]
def pt (e : Edge) (t : ℝ) : Plane :=
  ((e 0 0:ℝ)+t*((e 1 0:ℝ)-e 0 0),(e 0 1:ℝ)+t*((e 1 1:ℝ)-e 0 1))
def segment (e : Edge) := pt e '' Set.Icc (0:ℝ) 1
def up (e : Edge) (x : Plane) := ∃ w ∈ segment e, w.1 = x.1 ∧ x.2 < w.2
def edgeBox (e : Edge) (i j : ℕ) :=
  test ![lower (flat e) 0 i true,upper (flat e) 0 (i+1) true,
    lower (flat e) 1 j true,upper (flat e) 1 (j+1) true]
def edgeRay (e : Edge) (x y : ℚ) :=
  test ![lower (flat e) 0 x false,upper (flat e) 0 x false,lower (flat e) 1 y true]

theorem flat_x (e : Edge) (u v : ℝ) : atUV (flat e) 0 u v = (pt e u).1 := by
  simp [atUV,flat,liftEnd,pt]
theorem flat_y (e : Edge) (u v : ℝ) : atUV (flat e) 1 u v = (pt e u).2 := by
  simp [atUV,flat,liftEnd,pt]

theorem edgeBox_iff (e : Edge) (i j : ℕ) :
    edgeBox e i j = true ↔ ∃ w ∈ segment e, cell i j w := by
  rw [edgeBox,test_iff]
  simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,IsEmpty.forall_iff,
    and_true,lower_iff,upper_iff,MixedLE,if_true,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
    flat_x,flat_y]
  constructor
  · rintro ⟨u,v,a,b,c,h⟩
    exact ⟨_,⟨u,⟨a,by linarith⟩,rfl⟩,h⟩
  rintro ⟨_,⟨u,⟨a,b⟩,rfl⟩,m⟩
  exact ⟨u,0,a,le_rfl,by linarith,m⟩

theorem edgeRay_iff (e : Edge) (x y : ℚ) :
    edgeRay e x y = true ↔ up e (x,y) := by
  rw [edgeRay,test_iff]
  simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,IsEmpty.forall_iff,
    and_true,lower_iff,upper_iff,MixedLE,Bool.false_eq_true,if_false,if_true,flat_x,flat_y]
  constructor
  · rintro ⟨u,v,a,b,c,l,r,h⟩
    exact ⟨_,⟨u,⟨a,by linarith⟩,rfl⟩,le_antisymm r l,h⟩
  rintro ⟨_,⟨u,⟨a,b⟩,rfl⟩,hx,h⟩
  exact ⟨u,0,a,le_rfl,by linarith,hx.ge,hx.le,h⟩

end SmallCover.Draft.Ray
