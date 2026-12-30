import SmallCover.Draft.SlitPieces

/-! A common denominator certificate for a finite family of real
rectangles. Its value can be specified in advance. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

def AtScale (d : ℤ) (P : Set Plane) :=
  ∃ S : Set Rect, S.Finite ∧ positive S ∧ P = unitImage d (material S)
def Mark (d : ℤ) (x : ℝ) := ∃ v : ℤ, (d:ℝ)*x = v

variable {d w : ℤ} {P Q : Set Plane} {l r b t : ℝ}

theorem whole_mark (d x : ℤ) : Mark d (x:ℝ) := ⟨d*x,by push_cast; rfl⟩
theorem next_mark (d x : ℤ) : Mark d ((x:ℝ)+1) := ⟨d*(x+1),by push_cast; rfl⟩

theorem to_mesh (hd : 0 < d) (p : Plane) (Q : Set Plane) :
    p ∈ unitImage d Q ↔ ((d:ℝ)*p.1,(d:ℝ)*p.2) ∈ Q := by
  have dn : (d:ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨q,h,rfl⟩
    simpa only [mul_inv_cancel_left₀ dn,Prod.mk.eta] using h
  intro h
  exact ⟨_,h,Prod.ext (inv_mul_cancel_left₀ dn _) (inv_mul_cancel_left₀ dn _)⟩

theorem at_plate (hd : 0 < d) (x : l < r) (y : b < t)
    (a : Mark d l) (c : Mark d r) (e : Mark d b) (f : Mark d t) :
    AtScale d (plate l r b t) := by
  obtain ⟨l',u⟩ := a
  obtain ⟨r',v⟩ := c
  obtain ⟨b',g⟩ := e
  obtain ⟨t',h⟩ := f
  have z : (0:ℝ) < d := by exact_mod_cast hd
  refine ⟨{((l',b'),(r',t'))},finite_singleton _,?_,?_⟩
  · rintro A rfl
    exact ⟨Int.cast_lt (R:=ℝ) |>.mp (by rw [← u,← v]; exact mul_lt_mul_of_pos_left x z),
      Int.cast_lt (R:=ℝ) |>.mp (by rw [← g,← h]; exact mul_lt_mul_of_pos_left y z)⟩
  rw [one_face]
  ext p
  rw [to_mesh hd,plate_mem]
  simp only [box,mem_prod,mem_Icc,← u,← v,← g,← h,mul_le_mul_iff_of_pos_left z]

theorem AtScale.merge (a : AtScale d P) (b : AtScale d Q) : AtScale d (P ∪ Q) := by
  obtain ⟨S,s,u,rfl⟩ := a
  obtain ⟨T,t,v,rfl⟩ := b
  exact ⟨S ∪ T,s.union t,fun x h => h.elim (u x) (v x),
    by simp only [material_union,unitImage,stretch,image_union]⟩

theorem mesh_union {I : Type} {S : Set I} (f : I → Set Plane) (fin : S.Finite)
    (m : ∀ i ∈ S, AtScale d (f i)) : AtScale d (⋃ i ∈ S, f i) := by
  induction S,fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅,finite_empty,fun _ h => False.elim h,by simp [unitImage,material,stretch]⟩
  | @insert i S _ _ ih =>
    rw [biUnion_insert]
    exact (m _ (mem_insert _ _)).merge (ih (fun j h => m j (mem_insert_of_mem _ h)))

theorem AtScale.normal (hd : 0 < d) (hw : 0 < w) (h : AtScale d P) :
    AtScale (d*w) (unitImage w P) := by
  obtain ⟨S,s,u,rfl⟩ := h
  refine ⟨S,s,u,?_⟩
  ext p
  rw [to_mesh hw,to_mesh hd,to_mesh (mul_pos hd hw)]
  simp only [Int.cast_mul,mul_assoc]

theorem AtScale.poly (hd : 0 < d) (a : AtScale d P) (reg : regularJob P)
    (o : orthogonal P) : polygon P := by
  obtain ⟨S,s,u,e⟩ := a
  refine ⟨?_,reg,⟨d,S,hd,s,u,e⟩,o⟩
  rw [e]
  exact (compact_material s).image (dilation (show (0:ℝ) < (d:ℝ)⁻¹ by positivity)).continuous

end SmallCover.Draft.Mesh.Surgery

