import SmallCover

/-! Small instantiations, including a genuinely infinite demand universe. -/

noncomputable section
open scoped Classical

namespace SmallCoverExamples

def halflineHit (f : Bool) (x : ℝ) : Prop := if f then 0 ≤ x else x ≤ 0

theorem halfline_cover : SmallCover.Covers halflineHit Set.univ Finset.univ := by
  intro x hx
  by_cases h : 0 ≤ x
  · exact ⟨true, Finset.mem_univ _, by simpa [halflineHit] using h⟩
  · exact ⟨false, Finset.mem_univ _, by simpa [halflineHit] using (le_of_not_ge h)⟩

example : SmallCover.mass (fun _ : Bool => 0) = 2 := by
  rw [SmallCover.mass_zero]
  norm_num

example : SmallCover.Covers halflineHit Set.univ {true, false} := by
  intro x hx
  by_cases h : 0 ≤ x
  · exact ⟨true, by simp, by simpa [halflineHit] using h⟩
  · exact ⟨false, by simp, by simpa [halflineHit] using (le_of_not_ge h)⟩

/-- The containing grid-index box has 27 cells even at exact alignment. -/
example : (SmallCover.nearbyGrid (0, 0, 0)).card = 27 :=
  SmallCover.nearbyGrid_card _

/-- Homogenization retains the strict endpoint rather than rounding it away. -/
example : (3 : ℤ) < 4 ↔ (3 : ℤ) ≤ 4 - 1 := SmallCover.strict_integer_gap _ _

/-- A concrete cubic trace certificate, on an infinite demand universe. -/
theorem halfline_trace_bound : SmallCover.CubicTraceBound halflineHit Set.univ 4 0 := by
  intro s samples
  let label : ℝ → Finset Bool := fun x => Finset.univ.filter (fun f => halflineHit f x)
  have h := SmallCover.traceFamily_card_le_of_labels halflineHit Set.univ
    (SmallCover.pooled samples) label (by
      intro x hx y hy he
      apply Finset.ext
      intro i
      have hm := (Finset.ext_iff.mp he) (SmallCover.pooled samples i)
      simpa only [label, SmallCover.sampleTrace, Finset.mem_filter, Finset.mem_univ,
        true_and] using hm)
  have hc : Fintype.card (Finset Bool) = 4 := by norm_num [Fintype.card_finset]
  rw [hc] at h
  have hp : 1 ≤ (0 + 2 * s + 1) ^ 3 := one_le_pow₀ (by omega)
  nlinarith

/-- Instantiate the NEW theorem: net existence is derived from the trace
certificate for every possible doubling state, rather than supplied as input. -/
example (c : Bool → ℕ) : ∃ S : Finset Bool,
    S.card ≤ SmallCover.netSize 4 0 2 ∧ SmallCover.IsNet halflineHit Set.univ 2 c S :=
  SmallCover.net_exists_of_cubic_trace halflineHit Set.univ 4 0 2
    (by norm_num) (by norm_num) halfline_trace_bound c

example : ∃ S : Finset Bool,
    S.card ≤ SmallCover.netSize 4 0 2 ∧ SmallCover.Covers halflineHit Set.univ S :=
  SmallCover.cover_exists_of_cubic_trace halflineHit Set.univ 4 0 2 2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    halfline_trace_bound Finset.univ halfline_cover (by norm_num)

/-- Three-dimensional cube pieces now get their trace bound from the proved
arrangement construction, with no supplied trace certificate. -/
theorem cube_piece_traces (corner base : Bool → SmallCover.Point3) :
    SmallCover.CubicTraceBound
      (fun c x => x ∈ SmallCover.completePiece (SmallCover.unitCube (0, 0, 0)) (corner c) (base c))
      Set.univ 6912 6 := by
  simpa using SmallCover.completePiece_cubicTraceBound
    SmallCover.cubeLinear (SmallCover.cubeBias (0, 0, 0)) _
    (SmallCover.unitCube_cellwise (0, 0, 0)) corner base Set.univ

example (corner base : Bool → SmallCover.Point3) (c : Bool → ℕ) :
    ∃ S : Finset Bool, S.card ≤ SmallCover.netSize 6912 6 2 ∧
      SmallCover.IsNet
        (fun a x => x ∈ SmallCover.completePiece (SmallCover.unitCube (0, 0, 0)) (corner a) (base a))
        (SmallCover.unitCube (0, 0, 0)) 2 c S := by
  simpa using SmallCover.completePiece_net_exists
    SmallCover.cubeLinear (SmallCover.cubeBias (0, 0, 0)) _
    (SmallCover.unitCube_cellwise (0, 0, 0)) corner base
    (SmallCover.unitCube (0, 0, 0)) 2 (by norm_num) c

/-- Repeated planes and zero normals are admitted; this cell is a plane and
its closure is that same plane. -/
example : closure (SmallCover.affineCell
      (![SmallCover.coordinate3 0, SmallCover.coordinate3 0, 0] : Fin 3 → SmallCover.Point3 →L[ℝ] ℝ)
      (fun _ => 0) (fun _ => SmallCover.AffineSign.zero)) =
    {x : SmallCover.Point3 | x.1 = 0} := by
  rw [SmallCover.closure_affineCell _ _ _ (by
    refine ⟨(0, 0, 0), ?_⟩
    intro j
    fin_cases j <;> simp [SmallCover.AffineSign.holds, SmallCover.affineValue,
      SmallCover.coordinate3])]
  ext x
  simp [SmallCover.weakAffineCell, SmallCover.AffineSign.weak,
    SmallCover.affineValue, SmallCover.coordinate3, Fin.forall_fin_succ]

/-- The local budget is also derived, before restricting to encoded rational
candidates. The selected bases are certified to lie in the ambient region. -/
example (a : SmallCover.Point3) : ∃ B : Finset SmallCover.Point3,
    B.card ≤ 32 * (6 + 7) ^ 3 ∧
    (∀ z ∈ B, z ∈ interior (SmallCover.unitCube (0, 0, 0)) ∩ SmallCover.unitCube a) ∧
    SmallCover.Covers
      (fun z x => x ∈ SmallCover.completePiece (SmallCover.unitCube (0, 0, 0)) a z)
      (closure (interior (SmallCover.unitCube (0, 0, 0)) ∩ interior (SmallCover.unitCube a))) B := by
  simpa using SmallCover.local_demand_completePiece_cover
    SmallCover.cubeLinear (SmallCover.cubeBias (0, 0, 0)) _
    (SmallCover.unitCube_cellwise (0, 0, 0)) a

/-- An open interval is realized with a bounded common denominator, retaining
both strict endpoints. The bound here is deliberately coarse. -/
example : ∃ z : Fin 1 → ℝ, (∀ j, -1 ≤ z j ∧ z j ≤ 1) ∧
    (∀ i : Bool, SmallCover.integerForm
      ((fun (i : Bool) (_ : Fin 1) => if i then (1 : ℤ) else -1) i) z < (if i then (1 : ℤ) else 0)) ∧
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ 16 ∧ ∃ p : Fin 1 → ℤ, ∀ j, (q : ℝ) * z j = p j := by
  simpa using SmallCover.bounded_strict_integer_realization_bits
    (fun (i : Bool) (_ : Fin 1) => if i then (1 : ℤ) else -1)
    (fun (i : Bool) => if i then (1 : ℤ) else 0) (fun _ => true) 0
    (by intro i j; cases i <;> norm_num)
    (fun _ => (1 / 2 : ℝ)) (by intro j; norm_num)
    (by intro i; cases i <;> norm_num [SmallCover.integerForm_apply, Fin.sum_univ_succ])

/-- Codes include boundary translations and permit unreduced fractions. -/
example : ∃ e : SmallCover.TranslationCode 4,
    SmallCover.translationValue e = ((1 / 2 : ℝ), -1, 0) := by
  exact SmallCover.translationCode_of_denominator _ 4 2 (-4) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The adaptive search counts every rejected sample, across all weight
changes, for a cover of an infinite demand universe. -/
example (verify : SmallCover.SampleVerifier halflineHit Set.univ (SmallCover.netSize 4 0 2)) :
    (∑' t, SmallCover.FiniteProbability.survival SmallCover.samplingDraw
      (SmallCover.samplingNext halflineHit Set.univ 2 (SmallCover.netSize 4 0 2) verify)
      (SmallCover.samplingRank (8 * 2 * 2)) t
      (SmallCover.initialSamplingState halflineHit Set.univ 2 (SmallCover.netSize 4 0 2))) ≤ 64 := by
  have h := (SmallCover.randomized_search_expected_trials halflineHit Set.univ 4 0 2 2
    (by norm_num) (by norm_num) halfline_trace_bound verify).1
  norm_num at h ⊢
  exact h

/-- A translated one-dimensional arrangement with a repeated hyperplane and
an identically zero form. This checks label preservation with degeneracies. -/
def repeatedLineForms : Fin 3 → ℝ →L[ℝ] ℝ :=
  ![ContinuousLinearMap.id ℝ ℝ, ContinuousLinearMap.id ℝ ℝ, 0]

def shiftedLineOffsets : Fin 3 → ℝ := ![-1, -1, 0]

theorem shifted_line_same_signs : SmallCover.SameRealizedSigns
    repeatedLineForms (fun _ => 0) repeatedLineForms shiftedLineOffsets := by
  intro σ
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x + 1, fun j => ?_⟩
    have he : SmallCover.affineValue (repeatedLineForms j) (shiftedLineOffsets j) (x + 1) =
        SmallCover.affineValue (repeatedLineForms j) 0 x := by
      fin_cases j <;> simp [repeatedLineForms, shiftedLineOffsets, SmallCover.affineValue]
    rw [he]
    exact hx j
  · rintro ⟨y, hy⟩
    refine ⟨y - 1, fun j => ?_⟩
    have he : SmallCover.affineValue (repeatedLineForms j) 0 (y - 1) =
        SmallCover.affineValue (repeatedLineForms j) (shiftedLineOffsets j) y := by
      fin_cases j <;> simp [repeatedLineForms, shiftedLineOffsets, SmallCover.affineValue, sub_eq_add_neg]
    rw [he]
    exact hy j

def lineZeroCell : SmallCover.RealizedAffineCell repeatedLineForms (fun _ => 0) :=
  ⟨fun _ => SmallCover.AffineSign.zero, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, 0, by
      intro j
      fin_cases j <;> simp [SmallCover.AffineSign.holds, SmallCover.affineValue, repeatedLineForms]⟩⟩

/-- An included zero-sign boundary base is transported from 0 to 1; the
component-closure theorem applies despite the repeated and zero forms. -/
example :
    let D := SmallCover.affineCellSystem repeatedLineForms (fun _ => 0)
    let E := SmallCover.matchedAffineCellSystem repeatedLineForms (fun _ => 0)
      repeatedLineForms shiftedLineOffsets shifted_line_same_signs
    SmallCover.CellSystem.MatchedSets D E
      (closure (connectedComponentIn {x : ℝ | x ≤ 0} 0))
      (closure (connectedComponentIn {y : ℝ | y ≤ 1} 1)) := by
  intro D E
  have hi : D.SameIncidence E := SmallCover.affineCellSystem_sameIncidence _ _ _ _ shifted_line_same_signs
  have hm : SmallCover.CellSystem.MatchedSets D E {x : ℝ | x ≤ 0} {y : ℝ | y ≤ 1} := by
    intro σ x hx y hy
    have hx0 := hx 0
    have hy0 := hy 0
    change (σ.val 0).holds (x + 0) at hx0
    simp only [add_zero] at hx0
    change (σ.val 0).holds (y + -1) at hy0
    change x ≤ 0 ↔ y ≤ 1
    constructor
    · intro h
      have h' := SmallCover.AffineSign.weak_transfer .negative (σ.val 0) hx0 hy0 h
      change y + -1 ≤ 0 at h'
      linarith
    · intro h
      have h' : SmallCover.AffineSign.negative.weak (y + -1) := by change y + -1 ≤ 0; linarith
      exact SmallCover.AffineSign.weak_transfer .negative (σ.val 0) hy0 hx0 h'
  have hd : D.base lineZeroCell = 0 := by
    have h := (D.base_mem lineZeroCell) 0
    simpa [D, lineZeroCell, SmallCover.realizedRegion, SmallCover.affineCellSystem,
      SmallCover.affineValue, SmallCover.AffineSign.holds, repeatedLineForms] using h
  have he : E.base lineZeroCell = 1 := by
    have h := (E.base_mem lineZeroCell) 0
    change E.base lineZeroCell + -1 = 0 at h
    linarith
  have hc := hm.component_closure hi lineZeroCell
  simpa only [hd, he] using hc


/-- The strict upper bound x < 0 conflicts with the weak lower bound x >= 0.
The contradiction is read from the eliminated pair row. -/
example : ¬ SmallCover.MixedFeasible
    (fun i : Bool => fun _ : Fin 1 => if i then (1 : ℝ) else -1)
    (fun _ => 0) (fun _ => True) (fun i => i) := by
  rw [SmallCover.fourier_motzkin_step]
  rintro ⟨x,hx⟩
  have h := hx (Sum.inr (true,false)) (by
    norm_num [SmallCover.fmActive])
  simp [SmallCover.MixedSystem, SmallCover.fmMatrix, SmallCover.fmRhs,
    SmallCover.fmStrict, SmallCover.MixedLE] at h

/-- Replacing the strict row by a weak one restores the zero-dimensional
feasible face; elimination does not discard it. -/
example : SmallCover.MixedFeasible
    (fun i : Bool => fun _ : Fin 1 => if i then (1 : ℝ) else -1)
    (fun _ => 0) (fun _ => True) (fun _ => false) := by
  rw [SmallCover.fourier_motzkin_step]
  refine ⟨fun i => Fin.elim0 i, ?_⟩
  intro r _
  rcases r with i | ⟨i,j⟩ <;> simp [SmallCover.MixedLE, SmallCover.fmStrict, SmallCover.fmRhs]

/-- With no lower or upper constraints, the eliminated variable is still
reconstructible. This exercises the empty-list branch of the proof. -/
example : ∃ x : ℝ, (∀ i ∈ (∅ : Finset Bool), SmallCover.MixedLE true (0 : ℝ) x) ∧
    (∀ i ∈ (∅ : Finset Bool), SmallCover.MixedLE true x (0 : ℝ)) := by
  exact SmallCover.finite_mixed_bounds ∅ ∅ (fun _ : Bool => 0) (fun _ => 0)
    (fun _ => true) (fun _ => true) (by simp)


/-- Integer offsets are translated exactly, even with negative grid entries. -/
example : SmallCover.shiftedOffset (fun _ : Fin 1 => ![(2 : ℤ),-3,4])
    (fun _ => 5) (-2,3,1) 0 = -4 := by
  norm_num [SmallCover.shiftedOffset, SmallCover.gridCoordinates, Fin.sum_univ_succ]

/-- A corner on three cube boundary planes remains included after translation. -/
example : ((1,0,1) : SmallCover.Point3) + (-2,3,0) ∈
    SmallCover.unitCube ((0 : SmallCover.Point3) + (-2,3,0)) := by
  exact (SmallCover.unitCube_add_iff 0 (-2,3,0) (1,0,1)).mpr (by
    norm_num [SmallCover.unitCube])

/-- The fully assembled theorem accepts an empty region and empty benchmark;
no nonempty global-candidate assumption is needed. -/
example :
    let A : Matrix (Fin 0) (Fin 3) ℤ := fun _ _ => 0
    let b : Fin 0 → ℤ := fun _ => 0
    let f := SmallCover.integerSpatialForms A
    ∃ Z : Finset SmallCover.Grid3,
      (∀ z, z ∈ Z ↔ z ∈ SmallCover.occupiedGrid (∅ : Set SmallCover.Point3)) ∧ Z.card ≤ 0 ∧
      ∃ S : Finset (SmallCover.GlobalGridCandidate A b f ∅
        (SmallCover.candidateDenominator 0 0) Z),
        SmallCover.Covers (fun c x => x ∈ SmallCover.globalGridPiece c) ∅ S ∧
        (S.card : ℝ) ≤ 0 := by
  intro A b f
  have hP : SmallCover.Cellwise (SmallCover.affineCell f (fun j => (b j : ℝ))) ∅ := by
    intro σ hσ
    obtain ⟨x,_,hx⟩ := hσ
    exact hx.elim
  have h := SmallCover.global_encoded_cover A b f (SmallCover.integerSpatialForms_matrix A)
    ∅ (by simp) hP 0 (by intro j; exact Fin.elim0 j)
    (fun _ : Unit => (0 : SmallCover.Point3)) (fun _ => (0 : SmallCover.Point3)) ∅
    (by simp) (by intro x hx; exact hx.elim)
  simpa only [Fintype.card_fin, Finset.card_empty, Nat.mul_zero, Nat.cast_zero, mul_zero] using h

/-- Incompatible strict signs on the same rational affine form are rejected. -/
example : SmallCover.rationalSignFeasible
    (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℚ)) (fun _ => 0)
    ![SmallCover.AffineSign.positive,SmallCover.AffineSign.negative] = false := by
  rw [← Bool.not_eq_true, SmallCover.rationalSignFeasible_correct]
  rintro ⟨x,hx⟩
  have hp := hx 0
  have hn := hx 1
  norm_num [SmallCover.AffineSign.holds,Fin.sum_univ_succ] at hp hn
  linarith

-- Execute the compiled rational reconstruction, checking the strict midpoint.
/-- info: true -/
#guard_msgs in
#eval SmallCover.rationalSignPoint
    (fun _ : Fin 2 => fun _ : Fin 1 => (1 : ℚ)) ![0,-2]
    ![SmallCover.AffineSign.positive,SmallCover.AffineSign.negative] 0 == 1

-- The binding equality survives reconstruction exactly.
/-- info: true -/
#guard_msgs in
#eval SmallCover.rationalSignPoint
    (fun _ : Fin 1 => fun _ : Fin 1 => (1 : ℚ)) (fun _ => -1)
    (fun _ => SmallCover.AffineSign.zero) 0 == 1

-- Run spatial enumeration on one identically zero form: only its zero label.
/-- info: true -/
#guard_msgs in
#eval (SmallCover.rationalArrangementLabels (fun _ _ => (0 : ℚ)) (fun _ => 0) 1).card == 1

/-- A positive sign for an identically zero form is infeasible. -/
example : SmallCover.rationalSignFeasible
    (fun _ : Fin 1 => fun _ : Fin 1 => (0 : ℚ)) (fun _ => 0)
    (fun _ => SmallCover.AffineSign.positive) = false := by decide

/-- Forward input edges are traversed in either direction. -/
example : SmallCover.finiteReach
    (fun i j : Fin 4 => i.val+1 = j.val) 3 4 = Finset.univ := by decide

/-- Closing the negative open half-line includes zero but not the positive
half-line. The three indices encode negative, zero, and positive cells. -/
example : SmallCover.CellFlags.componentClosure
    (fun i j : Fin 3 => decide (i = j ∨ i = 1))
    (fun i => decide (i ≠ 1)) 0 1 = true ∧
    SmallCover.CellFlags.componentClosure
    (fun i j : Fin 3 => decide (i = j ∨ i = 1))
    (fun i => decide (i ≠ 1)) 0 2 = false := by decide

/-- Testing only the two open cells would miss this uncovered boundary cell. -/
example : SmallCover.CellFlags.missed (fun _ : Fin 3 => true)
    (fun _ : Fin 1 => fun i : Fin 3 => decide (i ≠ 1)) = {1} := by decide

/-- A repeated witness contributes twice to the doubling exponent. -/
example : SmallCover.historyExponent (fun c x : ℕ => c = x)
    (fun _ : Fin 2 => 7) 7 = 2 := by
  norm_num [SmallCover.historyExponent,Fin.sum_univ_succ]

/-- The geometric count retains repeated occurrences of the same boundary point. -/
example : SmallCover.witnessHitCount Set.univ
    (fun _ : Fin 2 => (0 : SmallCover.Point3)) 0 0 = 2 := by
  have hm : (0 : SmallCover.Point3) ∈ SmallCover.completePiece Set.univ 0 0 := by
    apply subset_closure
    apply mem_connectedComponentIn
    simp [SmallCover.unitCube]
  simp [SmallCover.witnessHitCount,hm]

/-- Bucket sizes 1 and 2, with per-code weights 1 and 2, give each member
of the larger bucket probability 2/5, not a uniform probability on buckets. -/
example :
    let key : Fin 3 → Bool := fun i => decide (0 < i.val)
    let e : Bool → ℕ := fun b => if b then 1 else 0
    (SmallCover.bucketDistribution key e).mass true *
      (1/(SmallCover.bucketCount key true : ℝ)) = 2/5 := by
  intro key e
  change (SmallCover.bucketDistribution key e).mass (key (1 : Fin 3)) *
    (1/(SmallCover.bucketCount key (key (1 : Fin 3)) : ℝ)) = 2/5
  rw [SmallCover.bucket_draw_exact]
  norm_num [SmallCover.doublingDistribution,SmallCover.mass,SmallCover.weight,
    key,e,Fin.sum_univ_succ]

-- Explicit elimination-row indexing is computed without a finite-type choice.
/-- info: true -/
#guard_msgs in
#eval (SmallCover.fmEventList 2 [(0 : Fin 1)]).length == 6

-- A computed lookup returns the representative of a binding equality cell.
/-- info: true -/
#guard_msgs in
#eval
  let A : Matrix (Fin 1) (Fin 3) ℚ := fun _ => ![1,0,0]
  let q := SmallCover.listedParameterLookup [(0 : Fin 1)] 0
    (by intro j; fin_cases j; simp) A (fun _ => -2) ![2,7,-4]
  [q 0,q 1,q 2] == [2,0,0]

-- A boundary point of a closed half-space fails its interior test.
/-- info: true -/
#guard_msgs in
#eval !(SmallCover.listedInteriorFlag [(0 : Fin 1)] 0
  (fun _ => ![(1 : ℚ),0,0]) (fun _ => 0)
  (fun σ => decide (σ 0 ≠ SmallCover.AffineSign.negative))
  (fun _ => SmallCover.AffineSign.zero))

-- The positive cell of that same closed half-space is in its interior.
/-- info: true -/
#guard_msgs in
#eval SmallCover.listedInteriorFlag [(0 : Fin 1)] 0
  (fun _ => ![(1 : ℚ),0,0]) (fun _ => 0)
  (fun σ => decide (σ 0 ≠ SmallCover.AffineSign.negative))
  (fun _ => SmallCover.AffineSign.positive)

-- A selected universal event coefficient is computed from the actual cube rows.
/-- info: true -/
#guard_msgs in
#eval SmallCover.rationalWitnessEventMatrix (fun _ : Fin 0 => fun _ : Fin 3 => (0 : ℚ))
  (SmallCover.witnessEventSeed 0 0) 0 == 1

-- The abstract two-bucket obstruction permits forty accepted updates with k=1.
example : SmallCover.LightTrace (SmallCover.twoBucketHit (N := 2^40))
    Set.univ 1 40 (SmallCover.twoBucketExponent 40) :=
  SmallCover.twoBucket_long_trace 40 40 le_rfl

-- Clearing three different denominators preserves the plane z = 1 exactly.
/-- info: true -/
#guard_msgs in
#eval
  let points : Fin 3 → Fin 3 → ℚ := ![![1/2,0,1],![0,1/3,1],![0,0,1]]
  let plane := SmallCover.rationalTriplePlane points
  [plane 0,plane 1,plane 2,plane 3] == [0,0,1,-1]

-- Degenerate triples intentionally produce a zero equation, not a selected face.
/-- info: true -/
#guard_msgs in
#eval
  let plane := SmallCover.rationalTriplePlane (fun _ => ![(0 : ℚ),0,0])
  [plane 0,plane 1,plane 2,plane 3] == [0,0,0,0]

-- Four-bit words and one-word input coordinates give the explicit 39-bit cap.
example : SmallCover.ramWordWidth 8 6 = 4 ∧ SmallCover.ramPlaneBits 8 6 1 = 39 := by
  have hw : SmallCover.ramWordWidth 8 6 = 4 := by
    change Nat.clog 2 (2^4) = 4
    exact Nat.clog_pow 2 4 (by decide)
  exact ⟨hw,by simp [SmallCover.ramPlaneBits,hw]⟩

-- The weight exponent tracks updates even for the earlier two-bucket example.
example : ∀ f : Unit ⊕ Fin (2^40), SmallCover.twoBucketExponent 40 f ≤ 40 :=
  SmallCover.lightTrace_exponent_le (SmallCover.twoBucketHit (N := 2^40))
    Set.univ 1 (SmallCover.twoBucket_long_trace 40 40 le_rfl)

-- Three extremely sparse integer indices still take exactly twelve count queries.
/-- info: true -/
#guard_msgs in
#eval
  let count := SmallCover.intervalCount {2,1000,4095}
  [0,1,2].map (SmallCover.selectByCounts count 12 0) == [2,1000,4095] &&
    SmallCover.selectCountCalls count 12 0 2 == 12

private def originParameterRows : List SmallCover.IntegerRow4 :=
  SmallCover.parameterCellRows [(0 : Fin 3),1,2]
    (fun i j => if i = j then (1 : ℚ) else 0) (fun _ => 0) (fun _ => .zero)

-- The same translation 0 has three original codes at denominator cap 3.
-- Exact counting and the sampler retain all three, even in this thin cell.
/-- info: true -/
#guard_msgs in
#eval
  SmallCover.enumeratingCodeCounter 3 originParameterRows == 3 &&
    [0,1,2].map (SmallCover.sampleLatticeCode SmallCover.enumeratingCodeCounter
      3 originParameterRows) == [(1,0,0,0),(2,0,0,0),(3,0,0,0)]

-- A strict rational halfspace is converted to the unit integer gap.
/-- info: true -/
#guard_msgs in
#eval
  let rows := SmallCover.parameterCellRows [(0 : Fin 3),1,2]
    (fun i j => if i = j then (if i = 0 then (1/2 : ℚ) else 1) else 0)
    (fun _ => 0) (fun i => if i = 0 then .positive else .zero)
  SmallCover.enumeratingCodeCounter 2 rows == 3

-- Zero event normals retain infeasible strict signs as empty cells.
/-- info: true -/
#guard_msgs in
#eval SmallCover.enumeratingCodeCounter 2
  (SmallCover.parameterCellRows [(0 : Fin 1)] (fun _ _ => (0 : ℚ))
    (fun _ => 0) (fun _ => .positive)) == 0

-- Canonical reduction preserves an unreduced height certificate.
example : |((3/6 : ℚ).num)| ≤ (2 : ℤ)^3 ∧ ((3/6 : ℚ).den : ℤ) ≤ 2^3 := by
  apply SmallCover.RatBits.num_den
  exact ⟨3,6,rfl,by norm_num,by norm_num,by norm_num⟩

-- Inversion at zero is included in the general arithmetic bound.
example : SmallCover.RatBits ((0 : ℚ)⁻¹) 0 := (SmallCover.ratBits_zero 0).inv

-- Selecting extrema does not add the heights of all input bounds. The
-- midpoint itself can introduce a product of two different denominators.
/-- info: true -/
#guard_msgs in
#eval SmallCover.rationalBetween ({0} : Finset ℕ) {0}
  (fun _ => (1/103 : ℚ)) (fun _ => (1/101 : ℚ)) == (102/10403 : ℚ)

/-- info: true -/
#guard_msgs in
#eval [0,1,2,3].map (fun d => SmallCover.rationalWitnessBits d 7) == [0,32,288,4560]

-- Different denominators are cleared together; the zero coefficient stays zero.
/-- info: true -/
#guard_msgs in
#eval List.ofFn (SmallCover.clearedCoefficients ![(1/2 : ℚ),1/3,-1/5,0]) == [15,10,-6,0]

-- The recorded queries follow both branches of the actual rank selector.
/-- info: true -/
#guard_msgs in
#eval
  let count := SmallCover.intervalCount {0,3,7}
  SmallCover.selectCountQueries count 3 0 2 == [(0,4),(4,6),(6,7)] &&
    SmallCover.selectCountQueries count 3 0 0 == [(0,4),(0,2),(0,1)] &&
    SmallCover.selectByCounts count 3 0 2 == 7

-- Lexicographic selection handles negative fractions, ties in the first two
-- coordinates, and the empty set without scanning any coordinate range.
/-- info: true -/
#guard_msgs in
#eval
  SmallCover.chooseRationalPoint {![(-1/2 : ℚ),0,3],![-1/2,0,-2],![0,-7,0]} == some ![-1/2,0,-2] &&
    SmallCover.chooseRationalPoint ∅ == none

-- The computed cell indices and anchor lookup retain an equality cell. The
-- other two coordinates are unconstrained and reconstructed as zero.
/-- info: true -/
#guard_msgs in
#eval
  let A : Matrix (Fin 1) (Fin 3) ℚ := fun _ k => if k = 0 then 1 else 0
  let b : Fin 1 → ℚ := fun _ => -1/3
  let point := SmallCover.listedParameterLookup [(0 : Fin 1)] 0
    (by intro j; fin_cases j; simp) A b ![1/3,37,-3]
  point == ![1/3,0,0] && SmallCover.rationalLabelAt A b point 0 == .zero

end SmallCoverExamples


namespace SmallCoverExamples
open SmallCover SmallCover.Draft

/-- The explicit numerical example in Theorem 8. -/
theorem threshold_example :
    Stars.Transfer.threshold (Stars.Transfer.countAxis (1/24)^3) =
      31 + (1:ℝ)/128 := by
  have e : Stars.Transfer.countAxis (1/24) = 4 := by
    have q : (1:ℝ)/(8*(1/24)) = 3 := by norm_num
    rw [Stars.Transfer.countAxis,q]
    norm_num
  rw [e,Stars.Transfer.threshold]
  norm_num

/-- A row with only candidate 0. Vertex 1 has unused subdivision slots
in the rectangular table and cannot reach this row. -/
example (F : ↥({({0} : Finset (Fin 2))} : Set (Finset (Fin 2)))) :
    let N := ({({0} : Finset (Fin 2))} : Set (Finset (Fin 2)))
    let R := Logic.Stretch.Arc N 1
    Logic.Stretch.chain R (Logic.Stretch.item 0) 3 (Logic.Stretch.demand F) ∧
    ¬ Logic.Stretch.chain R (Logic.Stretch.item 1) 3 (Logic.Stretch.demand F) := by
  intro N R
  have e : F.val = {0} := F.property
  exact ⟨Logic.Stretch.incident_iff.mpr (by simp [e]),
    fun q => (show (1:Fin 2) ∉ F.val by simp [e]) (Logic.Stretch.incident_iff.mp q)⟩

/-- Even with no input rows, a zero denominator cap admits no integer code. -/
example : Lattice.lattice (Lattice.system 0 []) = ∅ := by
  rw [Lattice.representation]
  simp [rowCodeSet,validTranslations,rawEncodings]

end SmallCoverExamples
