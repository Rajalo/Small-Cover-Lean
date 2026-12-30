import SmallCover.RationalWitnessEvents
import Mathlib.Data.List.FinRange

/-! A concrete rational program enumerating representatives of all witness
parameter cells. Its row lists are explicit and its points are computed by
Fourier--Motzkin back substitution, including all lower-dimensional cells.
This does not count bounded-denominator codes inside those cells. -/
namespace SmallCover

def witnessPlaneList (n t : ℕ) : List (WitnessPlane (Fin n) (Fin t)) :=
  (List.finRange n).map (fun j => Sum.inl (Sum.inl j)) ++
  ((List.finRange t).product (List.finRange 3)).map (fun p => Sum.inl (Sum.inr p)) ++
  ((List.finRange 3).product [false,true]).map Sum.inr

def witnessEventRows (n t : ℕ) : List (WitnessEvent (Fin n) (Fin t)) :=
  fmEventList 3 ((witnessPlaneList n t).product [false,true])

def fmEventSeed : (d : ℕ) → {I : Type*} → I → FMRows d I
  | 0, _, i => i
  | d+1, _, i => fmEventSeed d (Sum.inl i)

def witnessEventSeed (n t : ℕ) : WitnessEvent (Fin n) (Fin t) :=
  fmEventSeed 3 (Sum.inr (0,false),false)

theorem witnessPlaneList_complete (n t : ℕ) :
    ∀ r : WitnessPlane (Fin n) (Fin t), r ∈ witnessPlaneList n t := by
  intro r
  rcases r with (j | ⟨i,j⟩) | ⟨j,s⟩
  · simp [witnessPlaneList]
  · simp [witnessPlaneList,List.product]
  · cases s <;> simp [witnessPlaneList,List.product]

theorem witnessPlaneList_length (n t : ℕ) : (witnessPlaneList n t).length = n+3*t+6 := by
  simp [witnessPlaneList,List.product,List.length_flatMap]
  ring

theorem witnessEventRows_complete (n t : ℕ) :
    ∀ r : WitnessEvent (Fin n) (Fin t), r ∈ witnessEventRows n t := by
  apply fmEventList_complete
  rintro ⟨p,s⟩
  cases s <;> simp [List.product,witnessPlaneList_complete]

theorem witnessEventRows_length (n t : ℕ) :
    (witnessEventRows n t).length+1 ≤ (2*(n+3*t+6)+1)^8 := by
  have h := fmEventList_length_bound 3 ((witnessPlaneList n t).product [false,true])
  simpa [witnessEventRows,List.product,List.length_flatMap,witnessPlaneList_length,
    Nat.mul_comm] using h

def rationalWitnessParameters {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) : Finset (Fin 3 → ℚ) :=
  listedArrangementPoints (witnessEventRows n t) (witnessEventSeed n t)
    (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)

/-- For every real cube translation the program returns a rational translation
with the same realized augmented spatial labels. This is a computed finite
representative family, not a rational-denominator bound or a fixed cover. -/
theorem rationalWitnessParameters_cover {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (f : Fin n → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (a : Point3) :
    ∃ q ∈ rationalWitnessParameters A b w,
      WitnessSigns f (fun j => (b j : ℝ)) (fun i => vectorPoint (fun k => (w i k : ℝ)))
        a (vectorPoint (fun k => (q k : ℝ))) := by
  have hmat := rationalWitnessEventMatrix_matches (W := Fin t) A f hf
  have hb := rationalWitnessEventBias_matches A b w f hf
  obtain ⟨q,hq,h⟩ := listedArrangementPoints_cover (witnessEventRows n t) (witnessEventSeed n t)
    (witnessEventRows_complete n t) (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
    (witnessEventLinear f) (fun r k => congrFun (congrFun hmat r) k) a
  refine ⟨q,hq,?_⟩
  apply witnessEvents_preserve
  intro r
  have hr := (h r).symm
  rw [← congrFun hb r] at hr
  simpa only [witnessEvents_affine] using hr

theorem rationalWitnessParameters_card {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (f : Fin n → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    (rationalWitnessParameters A b w).card ≤ 32*(2*(n+3*t+6)+1)^24 := by
  have hmat := rationalWitnessEventMatrix_matches (W := Fin t) A f hf
  have h := listedArrangementPoints_card (witnessEventRows n t) (witnessEventSeed n t)
    (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
    (witnessEventLinear f) (fun r k => congrFun (congrFun hmat r) k)
  have he := witnessEventRows_length n t
  have hb : 2*(witnessEventRows n t).length+1 ≤ 2*(2*(n+3*t+6)+1)^8 := by omega
  apply h.trans
  calc
    _ ≤ 4*(2*(2*(n+3*t+6)+1)^8)^3 := by gcongr
    _ = _ := by
      generalize (2*(n+3*t+6)+1) = z
      ring

@[irreducible] def rationalWitnessLookup {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (a : Fin 3 → ℚ) : Fin 3 → ℚ :=
  listedParameterLookup (witnessEventRows n t) (witnessEventSeed n t)
    (witnessEventRows_complete n t) (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) a

theorem rationalWitnessLookup_mem {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (a : Fin 3 → ℚ) :
    rationalWitnessLookup A b w a ∈ rationalWitnessParameters A b w := by
  unfold rationalWitnessLookup
  exact (listedParameterLookup_spec _ _ _ _ _ _).1

theorem rationalWitnessLookup_label {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (a : Fin 3 → ℚ) :
    rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w)
      (rationalWitnessLookup A b w a) =
      rationalLabelAt (rationalWitnessEventMatrix A) (rationalWitnessEventBias A b w) a := by
  unfold rationalWitnessLookup
  exact (listedParameterLookup_spec _ _ _ _ _ _).2

theorem rationalWitnessLookup_preserves {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (f : Fin n → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) (a : Fin 3 → ℚ) :
    WitnessSigns f (fun j => (b j : ℝ)) (fun i => vectorPoint (fun k => (w i k : ℝ)))
      (vectorPoint (fun k => (a k : ℝ)))
      (vectorPoint (fun k => (rationalWitnessLookup A b w a k : ℝ))) := by
  have hmat := rationalWitnessEventMatrix_matches (W := Fin t) A f hf
  have hb := rationalWitnessEventBias_matches A b w f hf
  have hs := rationalWitnessLookup_label A b w a
  have ha := rationalLabelAt_holds _ (rationalWitnessEventBias A b w) (witnessEventLinear f) hmat a
  have hq := rationalLabelAt_holds _ (rationalWitnessEventBias A b w)
    (witnessEventLinear f) hmat (rationalWitnessLookup A b w a)
  apply witnessEvents_preserve
  intro r
  have he := ((AffineSign.holds_iff _ _).mp (ha r)).trans
    ((congrFun hs r).symm.trans ((AffineSign.holds_iff _ _).mp (hq r)).symm)
  simpa only [← congrFun hb r,witnessEvents_affine] using he

def rationalWitnessPartitionTest {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (m : ℕ) (σ : Fin m → AffineSign) : Bool :=
  rationalSignFeasible
    (fun j : Fin m => rationalWitnessEventMatrix A
      ((witnessEventRows n t).getD j.val (witnessEventSeed n t)))
    (fun j : Fin m => rationalWitnessEventBias A b w
      ((witnessEventRows n t).getD j.val (witnessEventSeed n t))) σ

/-- Feasibility-call counter for the actual incremental enumeration. Each call
has three variables; this counter is not a bit-operation bound. -/
def rationalWitnessPartitionCalls {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) : ℕ :=
  arrangementFeasibilityCalls (rationalWitnessPartitionTest A b w) (witnessEventRows n t).length

theorem rationalWitnessPartitionCalls_le {n t : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (f : Fin n → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k : ℝ)) :
    rationalWitnessPartitionCalls A b w ≤ 96*(2*(n+3*t+6)+1)^32 := by
  let rows := witnessEventRows n t
  let seed := witnessEventSeed n t
  let g := fun i => witnessEventLinear f (rows.getD i seed)
  let d := fun i => (rationalWitnessEventBias A b w (rows.getD i seed) : ℝ)
  have hmat := rationalWitnessEventMatrix_matches (W := Fin t) A f hf
  have htest : ∀ m σ, rationalWitnessPartitionTest A b w m σ = true ↔
      (affineCell (fun j : Fin m => g j.val) (fun j : Fin m => d j.val) σ).Nonempty := by
    intro m σ
    apply rationalSignFeasible_spatial
    funext j k
    exact congrFun (congrFun hmat (rows.getD j.val seed)) k
  have h := arrangementFeasibilityCalls_le g d (rationalWitnessPartitionTest A b w) htest rows.length
  have he := witnessEventRows_length n t
  have he' : rows.length ≤ (2*(n+3*t+6)+1)^8 := by dsimp [rows]; omega
  have hb : 2*rows.length+1 ≤ 2*(2*(n+3*t+6)+1)^8 := by dsimp [rows]; omega
  apply h.trans
  calc
    _ ≤ 12*(2*(n+3*t+6)+1)^8*(2*(2*(n+3*t+6)+1)^8)^3 := by gcongr
    _ = _ := by
      generalize (2*(n+3*t+6)+1) = z
      ring

end SmallCover
