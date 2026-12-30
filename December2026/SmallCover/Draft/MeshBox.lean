import SmallCover.Draft.TriangleCarriers
import SmallCover.Draft.ProjectionScan

/-! Compute the scan box by reading the three coordinates of every facet vertex. The extrema certificate is derived from the triangulated boundary and compactness. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxHeartbeats 2200000

open Grid Scan Set
variable {n : ℕ} {M : Fin n → Triple} {P : Set Point3}
def vertex (p : Triple) (v : Fin 3) := vectorPoint (fun i => (p v i:ℝ))
theorem vertex_eval (p : Triple) (v j : Fin 3) : coordinate3 j (vertex p v) = (p v j:ℝ) := by
  fin_cases j <;> rfl
theorem vertex_hit (p : Triple) (v : Fin 3) : facePoint p (vertex p v) := by
  fin_cases v
  · exact ⟨0,0,by norm_num,by norm_num,by norm_num,fun j => by rw [vertex_eval]; simp⟩
  · exact ⟨1,0,by norm_num,by norm_num,by norm_num,fun j => by rw [vertex_eval]; simp⟩
  exact ⟨0,1,by norm_num,by norm_num,by norm_num,fun j => by rw [vertex_eval]; simp⟩

theorem coordinate_open (j : Fin 3) : IsOpenMap (coordinate3 j) := by
  fin_cases j
  · exact isOpenMap_fst
  · exact isOpenMap_fst.comp isOpenMap_snd
  exact isOpenMap_snd.comp isOpenMap_snd

theorem vertex_bound (T : Triangulated M P) (co : IsCompact P) (j : Fin 3) (a b : ℝ)
    (bd : ∀ i v, (M i v j:ℝ) ∈ Icc a b) : ∀ x ∈ P, coordinate3 j x ∈ Icc a b := by
  have bound (x) (hx : x ∈ frontier P) : coordinate3 j x ∈ Icc a b := by
    obtain ⟨i,u,v,hu,hv,e,g⟩ := (T.mesh x).mp hx
    rw [g]
    have z : 0 ≤ 1-u-v := by linarith
    obtain ⟨a₀,b₀⟩ := bd i 0
    obtain ⟨a₁,b₁⟩ := bd i 1
    obtain ⟨a₂,b₂⟩ := bd i 2
    constructor
    · linarith only [mul_le_mul_of_nonneg_left a₀ z,mul_le_mul_of_nonneg_left a₁ hu,
        mul_le_mul_of_nonneg_left a₂ hv]
    linarith only [mul_le_mul_of_nonneg_left b₀ z,mul_le_mul_of_nonneg_left b₁ hu,
      mul_le_mul_of_nonneg_left b₂ hv]
  intro x hx
  obtain ⟨y,hy,lo⟩ := co.exists_isMinOn ⟨x,hx⟩ (coordinate3 j).continuous.continuousOn
  obtain ⟨z,hz,hi⟩ := co.exists_isMaxOn ⟨x,hx⟩ (coordinate3 j).continuous.continuousOn
  have sub : coordinate3 j '' interior P ⊆ Icc (coordinate3 j y) (coordinate3 j z) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨lo (interior_subset hv),hi (interior_subset hv)⟩
  have g := interior_mono sub
  rw [((coordinate_open j) _ isOpen_interior).interior_eq,interior_Icc] at g
  have l := bound y ⟨subset_closure hy,fun h => lt_irrefl _ (g ⟨y,h,rfl⟩).1⟩
  have u := bound z ⟨subset_closure hz,fun h => lt_irrefl _ (g ⟨z,h,rfl⟩).2⟩
  exact ⟨l.1.trans (lo hx),(hi hx).trans u.2⟩

variable [NeZero n]
def axisList (M : Fin n → Triple) (j : Fin 3) : Finset ℚ :=
  Finset.univ.image fun k : Fin n × Fin 3 => M k.1 k.2 j
theorem axis_nonempty (M : Fin n → Triple) (j) : (axisList M j).Nonempty :=
  Finset.univ_nonempty.image _
def floorVertex (M : Fin n → Triple) (j : Fin 3) := (axisList M j).min' (axis_nonempty M j)
def ceilVertex (M : Fin n → Triple) (j : Fin 3) := (axisList M j).max' (axis_nonempty M j)

theorem mesh_extrema (T : Triangulated M P) (co : IsCompact P) (j : Fin 3) :
    Extrema P (coordinate3 j) (floorVertex M j) (ceilVertex M j) := by
  have hit {a : ℚ} (ha : a ∈ axisList M j) : (a:ℝ) ∈ coordinate3 j '' P := by
    obtain ⟨⟨i,v⟩,_,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_,frontier_subset_iff_isClosed.mpr co.isClosed ((T.mesh _).mpr
      ⟨i,vertex_hit (M i) v⟩),vertex_eval _ _ _⟩
  refine ⟨hit (Finset.min'_mem _ _),hit (Finset.max'_mem _ _),vertex_bound T co _ _ _ ?_⟩
  intro i v
  have m : M i v j ∈ axisList M j := Finset.mem_image.mpr ⟨(i,v),Finset.mem_univ _,rfl⟩
  exact ⟨by exact_mod_cast (show floorVertex M j ≤ _ from Finset.min'_le _ _ m),
    by exact_mod_cast (show _ ≤ ceilVertex M j from Finset.le_max' _ _ m)⟩

def meshLo (M : Fin n → Triple) := vectorPoint fun j => (floorVertex M j:ℝ)
def meshHi (M : Fin n → Triple) := vectorPoint fun j => (ceilVertex M j:ℝ)
theorem mesh_box (T : Triangulated M P) (co : IsCompact P) : Box P (meshLo M) (meshHi M) :=
  ⟨mesh_extrema T co 0,mesh_extrema T co 1,mesh_extrema T co 2⟩

end SmallCover.Draft.Events
