import SmallCover.Draft.AxisStream

/-! Prefixes of the block order use at most four plane restrictions. Each subsequent successor query scans a linear number of cap and shell records. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
namespace Cursor
variable {C : Cutter} {D : Surface} {b : ℕ}
def blades (b : ℕ) (d : Fin 3) (i : ℤ) : List Step :=
  [((d,i*b),true),((d,(i+1)*b),false)]
def slab (C : Cutter) (D : Surface) (b : ℕ) (d : Fin 3) (i : ℤ) :=
  C.trim D (blades b d i)
theorem slab_set (h : C.ok D) (p : 0 < b) (d : Fin 3) (i : ℤ) :
    (slab C D b d i).material = slice D.material b d i := by
  have bp : (0:ℝ) < b := by exact_mod_cast p
  rw [slab,C.trim_shape _ _ h]
  ext x
  simp [blades,keep,half,slice,lt_div_iff₀ bp,div_lt_iff₀ bp,and_assoc]
  exact fun m _ _ => m
theorem slab_ok (h : C.ok D) (b : ℕ) (d : Fin 3) (i : ℤ) : C.ok (slab C D b d i) :=
  C.trim_valid _ _ h

def steps (C : Cutter) (D : Surface) (l : List Step) :=
  C.time D l + 128 * (5*(C.trim D l).n+D.n)
def rate (C : Cutter) := 6*C.factor + 128*(5*C.growth+1)
theorem steps_cost (h : C.ok D) (l : List Step) (hl : l.length ≤ 6) :
    steps C D l ≤ rate C * sortCost D.n := by
  have e : D.n ≤ sortCost D.n := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [steps,rate,add_mul,mul_assoc 6]
  apply Nat.add_le_add ((C.six_cost D h l hl).1.trans (Nat.mul_le_mul_right _ hl))
  rw [mul_assoc,add_mul,one_mul,mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add
    (Nat.mul_le_mul_left _ ((C.six_size D h l hl).trans (Nat.mul_le_mul_left _ e))) e)
end Cursor

end SmallCover.Draft.Clip
