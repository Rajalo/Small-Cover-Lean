import SmallCover.Draft.TriangleCarriers
import SmallCover.RationalFeasibility

/-! Fixed rational programs for intersection with an open box or a half-line. The only quantified coordinates are the two barycentric variables. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Grid Events
structure Cut where
  a : ℚ
  b : ℚ
  c : ℚ
  strict : Bool

def Cut.ok (r : Cut) (u v : ℝ) : Prop :=
  MixedLE r.strict (r.a*u + r.b*v) r.c
def simplex : Fin 3 → Cut :=
  ![⟨-1,0,0,false⟩,⟨0,-1,0,false⟩,⟨1,1,1,false⟩]

variable {m : ℕ}
def test (g : Fin m → Cut) :=
  let r := Sum.elim simplex g
  rationalMixedFeasible (fun i => ![(r i).a,(r i).b]) (fun i => (r i).c)
    (fun _ => true) (fun i => (r i).strict)

theorem test_iff (g : Fin m → Cut) :
    test g = true ↔ ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧ ∀ i, (g i).ok u v := by
  rw [test,rationalMixedFeasible_correct]
  have eq (x : Fin 2 → ℝ) : (∀ i, (simplex i).ok (x 0) (x 1)) ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0+x 1 ≤ 1 := by
    simp [Fin.forall_fin_succ,simplex,Cut.ok,MixedLE]
  simp only [MixedFeasible,MixedSystem,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,Matrix.cons_val_zero,Matrix.cons_val_one,
    forall_const,Sum.forall,Sum.elim_inl,Sum.elim_inr]
  constructor
  · rintro ⟨x,h,s⟩
    obtain ⟨a,b,c⟩ := (eq x).mp h
    exact ⟨x 0,x 1,a,b,c,s⟩
  rintro ⟨u,v,a,b,c,s⟩
  exact ⟨![u,v],(eq ![u,v]).mpr ⟨a,b,c⟩,s⟩

def atUV (p : Triple) (i : Fin 3) (u v : ℝ) :=
  (p 0 i:ℝ)+u*((p 1 i:ℝ)-p 0 i)+v*((p 2 i:ℝ)-p 0 i)
def upper (p : Triple) (i : Fin 3) (t : ℚ) (s : Bool) : Cut :=
  ⟨p 1 i-p 0 i,p 2 i-p 0 i,t-p 0 i,s⟩
def lower (p : Triple) (i : Fin 3) (t : ℚ) (s : Bool) : Cut :=
  ⟨p 0 i-p 1 i,p 0 i-p 2 i,p 0 i-t,s⟩

theorem upper_iff (p : Triple) (i : Fin 3) (t : ℚ) (s : Bool) (u v : ℝ) :
    (upper p i t s).ok u v ↔ MixedLE s (atUV p i u v) t := by
  cases s <;> simp [upper,Cut.ok,MixedLE,atUV] <;> constructor <;> intro h <;> linarith

theorem lower_iff (p : Triple) (i : Fin 3) (t : ℚ) (s : Bool) (u v : ℝ) :
    (lower p i t s).ok u v ↔ MixedLE s t (atUV p i u v) := by
  cases s <;> simp [lower,Cut.ok,MixedLE,atUV] <;> constructor <;> intro h <;> linarith

def boxHit (p : Triple) (z : Grid3) : Bool :=
  test ![lower p 0 z.1 true,upper p 0 (z.1+1) true,
    lower p 1 z.2.1 true,upper p 1 (z.2.1+1) true,
    lower p 2 z.2.2 true,upper p 2 (z.2.2+1) true]

def rayHit (p : Triple) (x y z : ℚ) : Bool :=
  test ![lower p 0 x false,upper p 0 x false,lower p 1 y false,upper p 1 y false,
    lower p 2 z true]

def onRay (p : Triple) (x : Point3) :=
  ∃ w, facePoint p w ∧ w.1 = x.1 ∧ w.2.1 = x.2.1 ∧ x.2.2 < w.2.2

def uvPoint (p : Triple) (u v : ℝ) :=
  (atUV p 0 u v,atUV p 1 u v,atUV p 2 u v)

theorem param (p : Triple) (u v : ℝ) (a : 0 ≤ u) (b : 0 ≤ v) (c : u+v ≤ 1) :
    facePoint p (uvPoint p u v) := by
  refine ⟨u,v,a,b,c,?_⟩
  intro j; fin_cases j <;> rfl

theorem boxHit_iff (p : Triple) (z : Grid3) :
    boxHit p z = true ↔ ∃ w, facePoint p w ∧ w ∈ strictCube (gridCorner z) := by
  rw [boxHit,test_iff]
  simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,IsEmpty.forall_iff,
    and_true,lower_iff,upper_iff,MixedLE,if_true,Rat.cast_add,Rat.cast_one,Rat.cast_intCast]
  constructor
  · rintro ⟨u,v,a,b,c,h⟩
    exact ⟨_,param p u v a b c,h⟩
  rintro ⟨w,⟨u,v,a,b,c,e⟩,h⟩
  have eq : w = uvPoint p u v := Prod.ext (e 0) (Prod.ext (e 1) (e 2))
  subst w
  exact ⟨u,v,a,b,c,h⟩

theorem rayHit_iff (p : Triple) (x y z : ℚ) :
    rayHit p x y z = true ↔ onRay p (x,y,z) := by
  rw [rayHit,test_iff]
  simp only [Fin.forall_fin_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,IsEmpty.forall_iff,
    and_true,lower_iff,upper_iff,MixedLE,Bool.false_eq_true,if_false,if_true]
  constructor
  · rintro ⟨u,v,a,b,c,xl,xu,yl,yu,h⟩
    exact ⟨_,param p u v a b c,le_antisymm xu xl,le_antisymm yu yl,h⟩
  rintro ⟨w,⟨u,v,a,b,c,e⟩,hx,hy,hz⟩
  have eq : w = uvPoint p u v := Prod.ext (e 0) (Prod.ext (e 1) (e 2))
  subst w
  exact ⟨u,v,a,b,c,hx.ge,hx.le,hy.ge,hy.le,hz⟩

end SmallCover.Draft.Ray
