import SmallCover.Draft.SpatialCrossing
import SmallCover.Draft.MeshQuery
import SmallCover.Draft.ArrangementCost

/-! The auxiliary planes separate all projected edges, even when a projection degenerates. They are discarded after labeling the original supporting planes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
variable {n B : ℕ} {M : Fin n → Triple} {P : Set Point3}

abbrev Tag (n : ℕ) := Fin n ⊕ Fin n × Fin 3 × Fin 3
def dir (p : Triple) (i j : Fin 3) : Fin 3 → ℚ :=
  if p i 0 = p j 0 then ![1,0,0] else ![p j 1-p i 1,p i 0-p j 0,0]
def off (p : Triple) (i j : Fin 3) :=
  -(dir p i j 0*p i 0 + dir p i j 1*p i 1)
def rows (M : Fin n → Triple) : Matrix (Tag n) (Fin 3) ℚ
  | .inl i => ratA M i
  | .inr (i,u,v) => dir (M i) u v
def rhs (M : Fin n → Triple) : Tag n → ℚ
  | .inl i => ratB M i
  | .inr (i,u,v) => off (M i) u v
abbrev forms (M : Fin n → Triple) := rationalSpatialForms (rows M)
abbrev biases (M : Fin n → Triple) (i) := (rhs M i : ℝ)
abbrev f (M : Fin n → Triple) := integerSpatialForms (planeRows M)
abbrev b (M : Fin n → Triple) (i) := (ratB M i : ℝ)
theorem left (M : Fin n → Triple) (i : Fin n) :
    forms M (.inl i) = f M i := by
  simp [forms,rationalSpatialForms,rows,ratA,f,integerSpatialForms]
theorem live (T : Triangulated M P) (t : Tag n) : ∃ v, forms M t v ≠ 0 := by
  have h : ∃ k, rows M t k ≠ 0 := by
    rcases t with i|⟨i,u,v⟩
    · obtain ⟨j,hj⟩ := T.proper i
      refine ⟨j,?_⟩
      simp only [rows,ratA,Int.cast_ne_zero]
      exact mul_ne_zero (tripleFrame _).pos.ne' hj
    by_cases e : M i u 0 = M i v 0
    · exact ⟨0,by simp [rows,dir,e]⟩
    exact ⟨1,by simp [rows,dir,e,sub_eq_zero]⟩
  obtain ⟨k,a⟩ := h
  refine ⟨spatialBasis k,?_⟩
  change spatialMatrix (rationalSpatialForms (rows M)) t k ≠ 0
  rw [rationalSpatialForms_matrix]
  change (rows M t k : ℝ) ≠ 0
  exact_mod_cast a

def clear (M : Fin n → Triple) (x : Point3) :=
  ∀ i, affineValue (forms M i) (biases M i) x ≠ 0
theorem avoids_all {x} (h : clear M x) (i : Fin n) : avoids (M i) x := by
  rintro u v t ⟨hx,hy⟩
  apply h (.inr (i,u,v))
  by_cases e : M i u 0 = M i v 0
  · simp [affineValue,forms,rationalSpatialForms,rows,Fin.sum_univ_succ,coordinate3,
      biases,rhs,off,dir,e,hx]
  simp [affineValue,forms,rationalSpatialForms,rows,Fin.sum_univ_succ,coordinate3,
    biases,rhs,off,dir,e,hx,hy]
  ring

theorem away (T : Triangulated M P) {x} (h : clear M x) : x ∉ frontier P := by
  intro a
  obtain ⟨i,g⟩ := (T.mesh x).mp a
  apply h (.inl i)
  rw [left]
  simpa only [biases,rhs,ratB,Rat.cast_intCast,f] using (plane_value g)

theorem row_bits (H : inputHeight M B) :
    (∀ i k, RatBits (rows M i k) (27*B+5)) ∧ (∀ i, RatBits (rhs M i) (27*B+5)) := by
  have a (i u k) : RatBits (M i u k) B :=
    ratBits_of_num_den _ _ (H i u k).1 (H i u k).2
  have d (i u v k) : RatBits (dir (M i) u v k) (B+B+1) := by
    unfold dir
    split
    · fin_cases k
      · exact ratBits_one.mono (by omega)
      · exact ratBits_zero _
      exact ratBits_zero _
    fin_cases k
    · exact (a _ _ _).sub (a _ _ _)
    · exact (a _ _ _).sub (a _ _ _)
    exact ratBits_zero _
  constructor
  · rintro (i|⟨i,u,v⟩) k
    · exact ratBits_integer _ _ ((plane_height H i).1 k)
    exact (d i u v k).mono (by omega)
  rintro (i|⟨i,u,v⟩)
  · exact ratBits_integer _ _ (plane_height H i).2
  exact ((((d i u v 0).mul (a i u 0)).add ((d i u v 1).mul (a i u 1))).neg).mono (by omega)

end SmallCover.Draft.MeshInput
