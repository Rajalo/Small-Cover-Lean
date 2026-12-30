import SmallCover.Draft.MeshHeights
import SmallCover.Draft.MeshBox

/-! A dyadic offset for every integer cell. Its vertical line misses all projected closed edges, including projections that collapse to one point. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Grid Events Set
def scale (B : ℕ) := (2:ℤ)^(27*B+5)
theorem scale_gt (B : ℕ) : 1 < scale B := by
  unfold scale
  exact one_lt_pow₀ (by norm_num) (by omega)

def edge (p : Triple) (i j : Fin 3) : Triple := ![p i,p j,p i]
def Size (p : Triple) (B : ℕ) :=
  ∀ i j, |(p i j).num| ≤ (2:ℤ)^B ∧ ((p i j).den:ℤ) ≤ (2:ℤ)^B

variable {p : Triple} {B : ℕ}
theorem edge_size (h : Size p B) (i j : Fin 3) : Size (edge p i j) B := by
  intro k l
  fin_cases k
  · exact h i l
  · exact h j l
  exact h i l

theorem edge_zero (p : Triple) (i j : Fin 3) (s) :
    (tripleFrame (edge p i j)).b s = 0 := by
  simp [tripleFrame,num,den,edge]
  ring

theorem edge_bound (h : Size p B) (i j : Fin 3) :
    let F := tripleFrame (edge p i j)
    Bound F.h (scale B) F.a F.b := by
  intro F
  have hh : inputHeight (fun _ : Fin 1 => edge p i j) B := fun _ => edge_size h i j
  let C := (2:ℤ)^(9*B)
  obtain ⟨g,_,a,_⟩ := frame_height hh 0
  have pC : 1 ≤ C := one_le_pow₀ (by norm_num)
  have e : scale B = 32*C*C*C := by
    unfold scale C
    rw [show 27*B+5=9*B+9*B+9*B+5 by omega, pow_add, pow_add, pow_add]
    ring
  have pos := scale_gt B
  have big : 2*C*C < scale B := by
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left pC (sq_nonneg C)]
  have zero : ∀ l, F.b l = 0 := edge_zero p i j
  change |F.h| ≤ C at g
  refine ⟨by nlinarith,?_,?_,?_⟩
  · intro l
    rw [abs_mul]
    have ha : |F.a l| ≤ 2*C := a l
    exact lt_of_le_of_lt (mul_le_mul g ha (abs_nonneg _) (by omega)) (by nlinarith)
  · intro l
    simp only [zero,mul_zero,abs_zero]
    omega
  intro k l
  simp only [minor2,zero,mul_zero,zero_mul,sub_zero,abs_zero]
  omega

def base (B : ℕ) (z : Grid3) : Point3 :=
  (z.1 + 1/(scale B:ℝ),z.2.1 + 1/(scale B:ℝ)^2,z.2.2 + (1:ℝ)/2)
theorem base_in (B : ℕ) (z : Grid3) : base B z ∈ strictCube (gridCorner z) := by
  have d : (1:ℝ) < scale B := by exact_mod_cast scale_gt B
  have g : (1:ℝ) < (scale B:ℝ)^2 := by nlinarith
  have a := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) d
  have b := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) g
  have pos : 0 < (scale B:ℝ) := by linarith
  simp only [base,strictCube,mem_setOf_eq,gridCorner]
  constructor
  · exact lt_add_of_pos_right _ (by positivity)
  refine ⟨by linarith,lt_add_of_pos_right _ (by positivity),by linarith,by linarith,by linarith⟩

def avoids (p : Triple) (x : Point3) : Prop :=
  ∀ i j : Fin 3, ∀ t : ℝ, ¬(x.1 = (p i 0:ℝ)+t*((p j 0:ℝ)-p i 0) ∧
    x.2.1 = (p i 1:ℝ)+t*((p j 1:ℝ)-p i 1))

theorem no_edge (h : Size p B) (z : Grid3) : avoids p (base B z) := by
  rintro i j t ⟨hx,hy⟩
  let F := tripleFrame (edge p i j)
  have hit : intersectsFlat F {0,1} ![z.1,z.2.1,z.2.2] (shift3 (scale B)) := by
    refine ⟨t,0,?_⟩
    intro k hk
    have ht := triple_equation (edge p i j) k t 0
    rw [zero_mul,add_zero] at ht
    apply Eq.trans _ ht
    congr 1
    simp only [mem_insert_iff,mem_singleton_iff] at hk
    rcases hk with rfl|rfl
    · exact hx
    exact hy
  have T := avoids_grid F (by have := scale_gt B; omega) (edge_bound h i j) _ _ hit
  have zero : ∀ l, F.b l = 0 := edge_zero p i j
  have bad := T ![(F.a 1:ℝ),-(F.a 0:ℝ),0] (by
    intro l hl; fin_cases l
    · exact (hl (by decide)).elim
    · exact (hl (by decide)).elim
    rfl)
    (by simp [orth,Fin.sum_univ_succ]; ring) (by simp [orth,zero])
  have ax : (F.a 0:ℝ) = 0 := by simpa using bad 1
  have absurd := T ![1,0,0] (by intro l hl; fin_cases l <;> simp_all)
    (by simp [orth,Fin.sum_univ_succ,ax]) (by simp [orth,zero]) 0
  simp at absurd

end SmallCover.Draft.Ray
