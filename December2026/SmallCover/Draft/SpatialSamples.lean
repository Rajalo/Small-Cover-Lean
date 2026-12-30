import SmallCover.Draft.ProjectedWalls

/-! Only the signs of the original planes are stored. Open chambers of the augmented arrangement provide transverse rational representatives for every required full-dimensional cell. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
variable {n : ℕ} {M : Fin n → Triple} {P : Set Point3}
abbrev Sample := Fin 3 → ℚ
def loc (q : Sample) := vectorPoint (fun k => (q k:ℝ))
def tag (M : Fin n → Triple) (q : Sample) := rationalLabelAt (rows M) (rhs M) q
def sign (M : Fin n → Triple) (q : Sample) (i : Fin n) := tag M q (.inl i)
def keep (M : Fin n → Triple) (q : Sample) : Bool :=
  decide (∀ j, tag M q j ≠ .zero) &&
    decide ((Finset.univ.filter (fun i => rayHit (M i) (q 0) (q 1) (q 2) = true)).card % 2 = 1)
def chamber (M : Fin n → Triple) (q : Sample) := affineCell (f M) (b M) (sign M q)
theorem located (M : Fin n → Triple) (q : Sample) :
    loc q ∈ affineCell (forms M) (biases M) (tag M q) :=
  rationalLabelAt_holds _ _ _ (rationalSpatialForms_matrix _) _
theorem restrictSigns {x q} (h : x ∈ affineCell (forms M) (biases M) (tag M q)) :
    x ∈ chamber M q := by
  intro i
  have a := h (.inl i)
  rw [left] at a
  exact a
theorem strict_iff {x q} (h : x ∈ affineCell (forms M) (biases M) (tag M q)) :
    (∀ j, tag M q j ≠ .zero) ↔ clear M x := by
  apply forall_congr'
  intro j
  rw [← (AffineSign.holds_iff _ _).mp (h j),ne_eq,ne_eq,← AffineSign.holds_iff]
  rfl

theorem keep_iff (T : Triangulated M P) (par : VerticalParity M P) (q) :
    keep M q = true ↔ clear M (loc q) ∧ loc q ∈ interior P := by
  rw [keep,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,strict_iff (located M q)]
  simp only [rayHit_iff]
  exact and_congr_right fun h => par _ (away T h) (avoids_all h)

theorem chamber_in (T : Triangulated M P) (par : VerticalParity M P) {q} (h : keep M q = true) :
    chamber M q ⊆ P := by
  have a := (keep_iff T par q).mp h
  have c : Cellwise (affineCell (f M) (b M)) P := by simpa [b,f,ratB] using T.cellwise
  exact c _ ⟨loc q,restrictSigns (located M q),interior_subset a.2⟩

variable [NeZero n]
def samples (M : Fin n → Triple) :=
  listedArrangementPoints Finset.univ.toList (.inl 0) (rows M) (rhs M)
theorem locate (M : Fin n → Triple) (x : Point3) :
    ∃ q ∈ samples M, x ∈ affineCell (forms M) (biases M) (tag M q) := by
  obtain ⟨q,h,e⟩ := listedArrangementPoints_cover Finset.univ.toList (.inl 0) (by simp)
    (rows M) (rhs M) (forms M)
    (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k) x
  exact ⟨q,h,fun j => (AffineSign.holds_iff _ _).mpr
    ((e j).symm.trans ((AffineSign.holds_iff _ _).mp (located M q j)))⟩
theorem kept_at (T : Triangulated M P) (par : VerticalParity M P) {x}
    (m : x ∈ interior P) (h : clear M x) :
    ∃ q ∈ samples M, keep M q = true ∧ x ∈ chamber M q := by
  obtain ⟨q,hq,l⟩ := locate M x
  refine ⟨q,hq,(keep_iff T par q).mpr ⟨(strict_iff (located M q)).mp ((strict_iff l).mpr h),?_⟩,
    restrictSigns l⟩
  refine chamber_inside (forms M) (biases M) ?_ l m h (located M q)
  intro y hy
  obtain ⟨i,e⟩ := (T.mesh y).mp hy
  refine ⟨.inl i,?_⟩
  rw [left]
  simpa only [f,biases,rhs,ratB,Rat.cast_intCast] using (plane_value e)

end SmallCover.Draft.MeshInput
