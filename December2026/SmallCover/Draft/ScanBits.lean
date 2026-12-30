import SmallCover.Draft.FacetBits

/-! The translated scan box can be exponentially far from the origin. Its indices and the rational ray queries still have uniformly bounded binary length. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Events Grid
variable {n B : ℕ} {M : Fin n → Triple}

theorem rat_floor_size {r : ℚ} (h : RatBits r B) :
    -(2:ℤ)^B ≤ ⌊r⌋ ∧ ⌊r⌋ ≤ (2:ℤ)^B := by
  obtain ⟨a,d,rfl,g,h₁,_⟩ := h
  have d1 : (1:ℚ) ≤ d := by exact_mod_cast g
  have dp : (0:ℚ) < d := by linarith
  have l : -(2:ℚ)^B ≤ a := by exact_mod_cast (abs_le.mp h₁).1
  have u : (a:ℚ) ≤ 2^B := by exact_mod_cast (abs_le.mp h₁).2
  have s : (2:ℚ)^B ≤ 2^B*d := le_mul_of_one_le_right (by positivity) d1
  constructor
  · rw [Int.le_floor]; push_cast
    exact (le_div_iff₀ dp).mpr (by linarith)
  have m := (Int.floor_le ((a:ℚ)/d)).trans ((div_le_iff₀ dp).mpr (u.trans s))
  exact_mod_cast m

theorem scale_size (B : ℕ) : RatBits (scale B:ℚ) (27*B+5) :=
  ratBits_integer _ _ (by rw [abs_of_pos (by have := scale_gt B; omega)]; exact le_rfl)

def pointWidth (B : ℕ) := B+1+((27*B+5)+(27*B+5))+1
def testWidth (B : ℕ) := pointWidth B+pointWidth B+1

theorem horizontal {x : ℚ} (h : RatBits x (B+1)) :
    RatBits (x+1/(scale B:ℚ)) (pointWidth B) :=
  (h.add (ratBits_one.div (scale_size B))).mono (by unfold pointWidth; omega)
theorem vertical {x : ℚ} (h : RatBits x (B+1)) :
    RatBits (x+1/(scale B:ℚ)^2) (pointWidth B) := by
  rw [sq]
  exact (h.add (ratBits_one.div ((scale_size B).mul (scale_size B)))).mono
    (by unfold pointWidth; omega)
theorem midpoint {x : ℚ} (h : RatBits x (B+1)) :
    RatBits (x+1/2) (pointWidth B) :=
  (h.add (ratBits_one.div ratBits_two)).mono (by unfold pointWidth; omega)
theorem widen {m C : ℕ} {g : Fin m → Cut} (h : ready C g) (a : C ≤ B) : ready B g :=
  ⟨h.1,fun i => ⟨(h.2 i).1.mono a,(h.2 i).2.1.mono a,(h.2 i).2.2.mono a⟩⟩

variable [NeZero n]
theorem index_size (h : inputHeight M B) (j : Fin 3) {x : ℤ} (hx : x ∈ integers M j) :
    RatBits (x:ℚ) (B+1) := by
  have s (r : ℚ) (e : r ∈ axisList M j) : RatBits r B := by
    obtain ⟨⟨i,k⟩,_,rfl⟩ := Finset.mem_image.mp e
    exact ratBits_of_num_den _ _ (h i k j).1 (h i k j).2
  have a := (rat_floor_size (s (floorVertex M j) (Finset.min'_mem _ _))).1
  have b := (rat_floor_size (s (ceilVertex M j) (Finset.max'_mem _ _))).2
  obtain ⟨l,u⟩ := Finset.mem_Icc.mp hx
  apply ratBits_integer
  rw [pow_succ,abs_le]
  have : 1 ≤ (2:ℤ)^B := one_le_pow₀ (by norm_num)
  constructor <;> omega

def verticalRows (B : ℕ) (z : Grid3) (p : Triple) :=
  rayRows p (z.1+1/(scale B:ℚ)) (z.2.1+1/(scale B:ℚ)^2) (z.2.2+1/2)
theorem spatial_program_bounds (h : inputHeight M B) {z : Grid3} (hz : z ∈ cells M)
    (i : Fin n) :
    ready (testWidth B) (boxRows (M i) z) ∧ ready (testWidth B) (verticalRows B z (M i)) := by
  obtain ⟨a,bc⟩ := Finset.mem_product.mp hz
  obtain ⟨b,c⟩ := Finset.mem_product.mp bc
  have x := index_size h 0 a
  have y := index_size h 1 b
  have t := index_size h 2 c
  have f : smallTriple (M i) B :=
    fun u j => ratBits_of_num_den _ _ (h i u j).1 (h i u j).2
  have g : smallTriple (M i) (B+1) := fun u j => (f u j).mono (by omega)
  have k : smallTriple (M i) (pointWidth B) :=
    fun u j => (f u j).mono (by unfold pointWidth; omega)
  exact ⟨widen (box_certificate g z x y t) (by unfold testWidth pointWidth; omega),
    ray_certificate k (horizontal x) (vertical y) (midpoint t)⟩

end SmallCover.Draft.Ray
