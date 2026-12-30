import SmallCover.AffineCells
import SmallCover.DerivedNetOracle

/-! The cubic coverage-pattern bound for actual complete pieces in a region
whose membership is determined by finitely many affine signs. -/
noncomputable section
open scoped Classical

namespace SmallCover

def coordinate3 : Fin 3 → Point3 →L[ℝ] ℝ :=
  ![ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ),
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)),
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))]

def cubeLinear (j : Fin 3 × Bool) : Point3 →L[ℝ] ℝ :=
  if j.2 then -coordinate3 j.1 else coordinate3 j.1

def cubeBias (a : Point3) (j : Fin 3 × Bool) : ℝ :=
  if j.2 then coordinate3 j.1 a + 1 else -coordinate3 j.1 a

theorem unitCube_iff_affine (a x : Point3) :
    x ∈ unitCube a ↔ ∀ j, 0 ≤ affineValue (cubeLinear j) (cubeBias a j) x := by
  simp [unitCube, Prod.forall, Fin.forall_fin_succ, Bool.forall_bool,
    cubeLinear, cubeBias, coordinate3, affineValue, and_assoc]

theorem unitCube_cellwise (a : Point3) :
    Cellwise (affineCell cubeLinear (cubeBias a)) (unitCube a) := by
  intro σ hσ y hy
  obtain ⟨x, hx, hxC⟩ := hσ
  rw [unitCube_iff_affine] at hxC ⊢
  intro j
  exact AffineSign.weak_transfer .positive (σ j) (hx j) (hy j) (hxC j)

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A sign formula is an explicit finite-plane representation of a region.
It permits nonconvex unions and boundary faces. -/
def signRegion (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (inside : (J → AffineSign) → Prop) : Set Point3 :=
  {x | inside (fun j => affineSign (affineValue (f j) (b j) x))}

omit [Fintype J] [DecidableEq J] in
theorem signRegion_cellwise (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (inside : (J → AffineSign) → Prop) : Cellwise (affineCell f b) (signRegion f b inside) := by
  intro σ hσ y hy
  obtain ⟨x, hx, hxP⟩ := hσ
  have he : (fun j => affineSign (affineValue (f j) (b j) y)) =
      (fun j => affineSign (affineValue (f j) (b j) x)) := by
    funext j
    exact ((AffineSign.holds_iff _ _).mp (hy j)).trans
      ((AffineSign.holds_iff _ _).mp (hx j)).symm
  change inside _ at hxP ⊢
  rw [he]
  exact hxP

/-- Every sample of t component closures has at most O((n+t)^3) coverage
patterns over the entire continuous demand set. -/
theorem completePiece_trace_bound {Candidate I : Type*} [Fintype I] [DecidableEq I]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P)
    (corner base : Candidate → Point3) (demand : Set Point3) (sample : I → Candidate) :
    (traceFamily (fun c x => x ∈ completePiece P (corner c) (base c)) demand sample).card ≤
      6912 * (Fintype.card J + Fintype.card I + 1) ^ 3 := by
  let F : J ⊕ (I × (Fin 3 × Bool)) → Point3 →L[ℝ] ℝ :=
    Sum.elim f (fun i => cubeLinear i.2)
  let B : J ⊕ (I × (Fin 3 × Bool)) → ℝ :=
    Sum.elim b (fun i => cubeBias (corner (sample i.1)) i.2)
  have hPref : Cellwise (affineCell F B) P := hP.refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inl j), fun x hx j => hx (Sum.inl j)⟩)
  have hint : Cellwise (affineCell F B) (interior P) :=
    cellwise_interior (affineCell F B) (affineCell_cover F B)
      (affineCell_closure_cellwise F B) P hPref
  have hcube (i : I) : Cellwise (affineCell F B) (unitCube (corner (sample i))) := by
    intro σ hσ y hy
    obtain ⟨x, hx, hxC⟩ := hσ
    rw [unitCube_iff_affine] at hxC ⊢
    intro j
    exact AffineSign.weak_transfer .positive (σ (Sum.inr (i, j)))
      (hx (Sum.inr (i, j))) (hy (Sum.inr (i, j))) (hxC j)
  have h := affine_component_closure_trace_bound F B
    (fun c => interior P ∩ unitCube (corner c)) base demand sample
    (fun i => hint.inter (hcube i)) 3 (by norm_num [Point3, Module.finrank_prod])
  change (traceFamily (fun c x => x ∈ completePiece P (corner c) (base c)) demand sample).card ≤ _ at h
  have he : Fintype.card (J ⊕ (I × (Fin 3 × Bool))) =
      Fintype.card J + 6 * Fintype.card I := by simp [Nat.mul_comm]
  rw [he] at h
  apply h.trans
  have hbase : 2 * (Fintype.card J + 6 * Fintype.card I) + 1 ≤
      12 * (Fintype.card J + Fintype.card I + 1) := by omega
  calc
    (3 + 1) * (2 * (Fintype.card J + 6 * Fintype.card I) + 1) ^ 3
        ≤ 4 * (12 * (Fintype.card J + Fintype.card I + 1)) ^ 3 := by gcongr
    _ = _ := by ring

/-- The geometric hypothesis of the weighted epsilon-net theorem, now derived
for complete pieces from a finite-plane representation of the input region. -/
theorem completePiece_cubicTraceBound {Candidate : Type*} [Fintype Candidate]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P)
    (corner base : Candidate → Point3) (demand : Set Point3) :
    CubicTraceBound (fun c x => x ∈ completePiece P (corner c) (base c))
      demand 6912 (Fintype.card J) := by
  intro s samples
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.mul_comm s 2]
    using completePiece_trace_bound f b P hP corner base demand (pooled samples)

theorem signRegion_cubicTraceBound {Candidate : Type*} [Fintype Candidate]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (inside : (J → AffineSign) → Prop)
    (corner base : Candidate → Point3) (demand : Set Point3) :
    CubicTraceBound (fun c x => x ∈ completePiece (signRegion f b inside) (corner c) (base c))
      demand 6912 (Fintype.card J) :=
  completePiece_cubicTraceBound f b _ (signRegion_cellwise f b inside) corner base demand

end SmallCover
