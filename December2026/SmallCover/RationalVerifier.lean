import SmallCover.RationalPointChoice
import SmallCover.VerifierBits

/-! A rational, finite cover verifier. The demand is the closure of the input
interior intersected with the interior of one fixed cube. On failure the
program reconstructs a rational point of an uncovered arrangement cell.
Neither real-set decisions nor classical choice occur in the program. -/
namespace SmallCover.RationalVerifier

def rows (n s : ℕ) : List (CoverPlaneIndex (Fin n) (Fin s)) :=
  (List.finRange n).map Sum.inl ++
    ((none :: (List.finRange s).map some).product
      ((List.finRange 3).product [false,true])).map Sum.inr

def seed (n s : ℕ) : CoverPlaneIndex (Fin n) (Fin s) := .inr (none,0,false)

theorem rows_complete (n s : ℕ) : ∀ j : CoverPlaneIndex (Fin n) (Fin s), j ∈ rows n s := by
  intro r
  rcases r with j | ⟨i,j,v⟩
  · simp [rows]
  · cases i <;> cases v <;> simp [rows,List.product]

theorem rows_length (n s : ℕ) : (rows n s).length = n+6*(s+1) := by
  simp [rows,List.product,List.length_flatMap,List.map_const',List.sum_replicate,Function.comp_def]
  omega

abbrev Cells {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner : Fin s → Fin 3 → ℚ) :=
  ListedPointCell (rows n s) (seed n s) (rationalCoverMatrix A) (rationalCoverOffsets b grid corner)

def anchor {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner : Fin s → Fin 3 → ℚ) (base : Fin s → Fin 3 → ℚ)
    (i : Fin s) : Cells A b grid corner :=
  listedPointAnchor (rows n s) (seed n s) (rows_complete n s)
    (rationalCoverMatrix A) (rationalCoverOffsets b grid corner) (base i)

def input {n s : ℕ} {A : Matrix (Fin n) (Fin 3) ℚ} {b : Fin n → ℚ}
    {grid : Fin 3 → ℚ} {corner : Fin s → Fin 3 → ℚ}
    (inside : (Fin n → AffineSign) → Bool) (q : Cells A b grid corner) : Bool :=
  inside (fun j => listedPointLabel q (.inl j))

def cube {n s : ℕ} {A : Matrix (Fin n) (Fin 3) ℚ} {b : Fin n → ℚ}
    {grid : Fin 3 → ℚ} {corner : Fin s → Fin 3 → ℚ}
    (i : Option (Fin s)) (q : Cells A b grid corner) : Bool :=
  decide (∀ j : Fin 3 × Bool, listedPointLabel q (.inr (i,j)) ≠ .negative)

def ambient {n s : ℕ} {A : Matrix (Fin n) (Fin 3) ℚ} {b : Fin n → ℚ}
    {grid : Fin 3 → ℚ} {corner : Fin s → Fin 3 → ℚ}
    (inside : (Fin n → AffineSign) → Bool) (i : Fin s) (q : Cells A b grid corner) : Bool :=
  CellFlags.interior listedPointFace (input inside) q && cube (some i) q

def demand {n s : ℕ} {A : Matrix (Fin n) (Fin 3) ℚ} {b : Fin n → ℚ}
    {grid : Fin 3 → ℚ} {corner : Fin s → Fin 3 → ℚ}
    (inside : (Fin n → AffineSign) → Bool) (q : Cells A b grid corner) : Bool :=
  CellFlags.closure listedPointFace (fun r =>
    CellFlags.interior listedPointFace (input inside) r &&
      CellFlags.interior listedPointFace (cube none) r) q

def hit {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner base : Fin s → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (i : Fin s) (q : Cells A b grid corner) : Bool :=
  CellFlags.componentClosure listedPointFace (ambient inside i) (anchor A b grid corner base i) q

def missedPoints {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner base : Fin s → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) : Finset (Fin 3 → ℚ) :=
  (CellFlags.missed (demand inside) (hit A b grid corner base inside)).image Subtype.val

def run {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner base : Fin s → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) : Option (Fin 3 → ℚ) :=
  (chooseRationalPoint (missedPoints A b grid corner base inside)).map
    (fun q => rationalCoverPoint A b grid corner
      (rationalLabelAt (rationalCoverMatrix A) (rationalCoverOffsets b grid corner) q))

section Correctness
variable {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (grid : Fin 3 → ℚ) (corner base : Fin s → Fin 3 → ℚ)
  (inside : (Fin n → AffineSign) → Bool)
  (f : Fin n → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = fun j k => (A j k : ℝ))

noncomputable def system : CellSystem Point3 (Cells A b grid corner) :=
  listedPointSystem (rows n s) (seed n s) (rows_complete n s)
    (rationalCoverMatrix A) (rationalCoverOffsets b grid corner)
    (coverPlanes f) (rationalCoverMatrix_matches A f hf)

theorem region_eq (q : Cells A b grid corner) :
    (system A b grid corner f hf).region q =
      affineCell (coverPlanes f)
        (coverOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (grid k : ℝ)))
          (fun i => vectorPoint (fun k => (corner i k : ℝ)))) (listedPointLabel q) := by
  rw [rationalCoverOffsets_matches]
  rfl

theorem face_correct (q r : Cells A b grid corner) : listedPointFace q r = true ↔
    (system A b grid corner f hf).region q ⊆ closure ((system A b grid corner f hf).region r) :=
  listedPointFace_correct _ _ _ _ _ _ _ q r

theorem input_correct (q : Cells A b grid corner) (x : Point3)
    (hx : x ∈ (system A b grid corner f hf).region q) :
    input inside q = true ↔ x ∈ signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true) := by
  rw [region_eq] at hx
  exact (signRegion_mem_of_cell f (fun j => (b j : ℝ)) (fun σ => inside σ = true)
    (fun j => listedPointLabel q (.inl j))
    (fun j => hx (.inl j))).symm

theorem cube_correct (i : Option (Fin s)) (q : Cells A b grid corner) (x : Point3)
    (hx : x ∈ (system A b grid corner f hf).region q) :
    cube i q = true ↔ x ∈ unitCube
      (i.elim (vectorPoint (fun k => (grid k : ℝ)))
        (fun j => vectorPoint (fun k => (corner j k : ℝ)))) := by
  rw [region_eq] at hx
  rw [cube,decide_eq_true_eq,unitCube_iff_affine]
  exact forall_congr' fun j => AffineSign.nonnegative_iff (hx (.inr (i,j)))

theorem input_cellwise : Cellwise (system A b grid corner f hf).region
    (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) := by
  intro q hq y hy
  obtain ⟨x,hx,hP⟩ := hq
  exact (input_correct A b grid corner inside f hf q y hy).mp
    ((input_correct A b grid corner inside f hf q x hx).mpr hP)

theorem cube_cellwise (i : Option (Fin s)) : Cellwise (system A b grid corner f hf).region
    (unitCube (i.elim (vectorPoint (fun k => (grid k : ℝ)))
      (fun j => vectorPoint (fun k => (corner j k : ℝ))))) := by
  intro q hq y hy
  obtain ⟨x,hx,hP⟩ := hq
  exact (cube_correct A b grid corner f hf i q y hy).mp
    ((cube_correct A b grid corner f hf i q x hx).mpr hP)

theorem ambient_correct (i : Fin s) (q : Cells A b grid corner) (x : Point3)
    (hx : x ∈ (system A b grid corner f hf).region q) :
    ambient inside i q = true ↔ x ∈
      interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        unitCube (vectorPoint (fun k => (corner i k : ℝ))) := by
  have hp := CellFlags.interior_correct (system A b grid corner f hf) listedPointFace
    (face_correct A b grid corner f hf) _ (input_cellwise A b grid corner inside f hf)
    (input inside) (input_correct A b grid corner inside f hf) hx
  simp only [ambient,Bool.and_eq_true]
  exact and_congr hp (cube_correct A b grid corner f hf (some i) q x hx)

theorem demand_correct (q : Cells A b grid corner) (x : Point3)
    (hx : x ∈ (system A b grid corner f hf).region q) : demand inside q = true ↔
    x ∈ closure (interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
      interior (unitCube (vectorPoint (fun k => (grid k : ℝ))))) := by
  let D := system A b grid corner f hf
  have hP := input_cellwise A b grid corner inside f hf
  have hC := cube_cellwise A b grid corner f hf none
  apply CellFlags.closure_correct D listedPointFace (face_correct A b grid corner f hf) _
    ((cellwise_interior D.region D.cover D.frontier _ hP).inter
      (cellwise_interior D.region D.cover D.frontier _ hC)) _ _ hx
  intro r y hy
  rw [Bool.and_eq_true]
  exact and_congr
    (CellFlags.interior_correct D listedPointFace (face_correct A b grid corner f hf)
      _ hP (input inside) (input_correct A b grid corner inside f hf) hy)
    (CellFlags.interior_correct D listedPointFace (face_correct A b grid corner f hf)
      _ hC (cube none) (cube_correct A b grid corner f hf none) hy)

theorem hit_correct
    (hbase : ∀ i, vectorPoint (fun k => (base i k : ℝ)) ∈
      interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        unitCube (vectorPoint (fun k => (corner i k : ℝ))))
    (i : Fin s) (q : Cells A b grid corner) (x : Point3)
    (hx : x ∈ (system A b grid corner f hf).region q) :
    hit A b grid corner base inside i q = true ↔ x ∈
      completePiece (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true))
        (vectorPoint (fun k => (corner i k : ℝ))) (vectorPoint (fun k => (base i k : ℝ))) := by
  let D := system A b grid corner f hf
  have hA := (cellwise_interior D.region D.cover D.frontier _
    (input_cellwise A b grid corner inside f hf)).inter (cube_cellwise A b grid corner f hf (some i))
  exact CellFlags.componentClosure_at_base D listedPointFace (face_correct A b grid corner f hf)
    _ hA (ambient inside i) (ambient_correct A b grid corner inside f hf i)
    (anchor A b grid corner base i) _ (hbase i)
    (listedPointAnchor_mem _ _ _ _ _ _ _ (base i)) q x hx

include hf in
theorem run_none_iff
    (hbase : ∀ i, vectorPoint (fun k => (base i k : ℝ)) ∈
      interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        unitCube (vectorPoint (fun k => (corner i k : ℝ)))) :
    run A b grid corner base inside = none ↔
      ∀ x ∈ closure (interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        interior (unitCube (vectorPoint (fun k => (grid k : ℝ))))),
        ∃ i, x ∈ completePiece (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true))
          (vectorPoint (fun k => (corner i k : ℝ))) (vectorPoint (fun k => (base i k : ℝ))) := by
  rw [run,Option.map_eq_none',chooseRationalPoint_none,missedPoints,
    Finset.image_eq_empty,CellFlags.missed_empty_iff]
  exact CellFlags.covers_correct (system A b grid corner f hf) _ (demand inside)
    (demand_correct A b grid corner inside f hf) _ (hit A b grid corner base inside)
    (hit_correct A b grid corner base inside f hf hbase)

include hf in
theorem run_some_correct
    (hbase : ∀ i, vectorPoint (fun k => (base i k : ℝ)) ∈
      interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        unitCube (vectorPoint (fun k => (corner i k : ℝ))))
    (x : Fin 3 → ℚ) (hx : run A b grid corner base inside = some x) :
    vectorPoint (fun k => (x k : ℝ)) ∈
      closure (interior (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true)) ∩
        interior (unitCube (vectorPoint (fun k => (grid k : ℝ))))) ∧
      ∀ i, vectorPoint (fun k => (x k : ℝ)) ∉
        completePiece (signRegion f (fun j => (b j : ℝ)) (fun σ => inside σ = true))
          (vectorPoint (fun k => (corner i k : ℝ))) (vectorPoint (fun k => (base i k : ℝ))) := by
  obtain ⟨q,hq,rfl⟩ := Option.map_eq_some'.mp hx
  have hqm := chooseRationalPoint_mem _ q hq
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hqm
  let D := system A b grid corner f hf
  have hs : (affineCell (coverPlanes f)
      (coverOffsets (fun j => (b j : ℝ)) (vectorPoint (fun k => (grid k : ℝ)))
        (fun i => vectorPoint (fun k => (corner i k : ℝ)))) (listedPointLabel r)).Nonempty := by
    rw [← region_eq A b grid corner f hf r]
    exact D.nonempty r
  have hp := rationalCoverPoint_mem A b grid corner f hf (listedPointLabel r) hs
  have hp' : vectorPoint (fun k => (rationalCoverPoint A b grid corner (listedPointLabel r) k : ℝ)) ∈
      D.region r := by rw [region_eq]; exact hp
  exact (CellFlags.missed_cell_witness D _ (demand inside)
    (demand_correct A b grid corner inside f hf) _ (hit A b grid corner base inside)
    (hit_correct A b grid corner base inside f hf hbase) hr).2 _ hp'

end Correctness

theorem run_some_reconstructed {n s : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (grid : Fin 3 → ℚ) (corner base : Fin s → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (x : Fin 3 → ℚ)
    (hx : run A b grid corner base inside = some x) :
    ∃ σ, x = rationalCoverPoint A b grid corner σ := by
  obtain ⟨q,_,he⟩ := Option.map_eq_some'.mp hx
  exact ⟨rationalLabelAt _ _ q,he.symm⟩

end SmallCover.RationalVerifier
