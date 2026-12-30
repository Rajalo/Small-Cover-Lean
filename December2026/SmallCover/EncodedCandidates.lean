import SmallCover.Encoding
import SmallCover.PolyhedralTraces

/-! Concrete finite candidate codes: an unreduced rational cube translation
and a realized spatial sign cell meeting its ambient region. Different cells
may name the same component; all such codes remain distinct candidates. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

abbrev RawTranslation := ℤ × ℤ × ℤ × ℤ

def validTranslations (H : ℕ) : Finset RawTranslation :=
  (rawEncodings H).filter (fun e =>
    -e.1 ≤ e.2.1 ∧ e.2.1 ≤ e.1 ∧ -e.1 ≤ e.2.2.1 ∧ e.2.2.1 ≤ e.1 ∧
    -e.1 ≤ e.2.2.2 ∧ e.2.2.2 ≤ e.1)

abbrev TranslationCode (H : ℕ) := ↥(validTranslations H)

def translationValue {H : ℕ} (e : TranslationCode H) : Point3 :=
  ((e.val.2.1 : ℝ) / e.val.1, (e.val.2.2.1 : ℝ) / e.val.1, (e.val.2.2.2 : ℝ) / e.val.1)

theorem translationCode_denominator {H : ℕ} (e : TranslationCode H) :
    1 ≤ e.val.1 ∧ e.val.1 ≤ H := by
  exact Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp e.property).1).1

theorem translationValue_bounds {H : ℕ} (e : TranslationCode H) :
    -1 ≤ (translationValue e).1 ∧ (translationValue e).1 ≤ 1 ∧
    -1 ≤ (translationValue e).2.1 ∧ (translationValue e).2.1 ≤ 1 ∧
    -1 ≤ (translationValue e).2.2 ∧ (translationValue e).2.2 ≤ 1 := by
  have hq : (0 : ℝ) < e.val.1 := by exact_mod_cast (show (0 : ℤ) < e.val.1 by
    have := (translationCode_denominator e).1; omega)
  have hp := (Finset.mem_filter.mp e.property).2
  dsimp [translationValue]
  constructor
  · apply (le_div_iff₀ hq).mpr; norm_num; exact_mod_cast hp.1
  constructor
  · apply (div_le_iff₀ hq).mpr; norm_num; exact_mod_cast hp.2.1
  constructor
  · apply (le_div_iff₀ hq).mpr; norm_num; exact_mod_cast hp.2.2.1
  constructor
  · apply (div_le_iff₀ hq).mpr; norm_num; exact_mod_cast hp.2.2.2.1
  constructor
  · apply (le_div_iff₀ hq).mpr; norm_num; exact_mod_cast hp.2.2.2.2.1
  · apply (div_le_iff₀ hq).mpr; norm_num; exact_mod_cast hp.2.2.2.2.2

/-- A normalized point with a common bounded integer denominator has an
actual translation code; no coprimality condition is imposed. -/
theorem translationCode_of_denominator {H : ℕ} (a : Point3) (q px py pz : ℤ)
    (hq : 1 ≤ q) (hH : q ≤ H)
    (ha : -1 ≤ a.1 ∧ a.1 ≤ 1 ∧ -1 ≤ a.2.1 ∧ a.2.1 ≤ 1 ∧ -1 ≤ a.2.2 ∧ a.2.2 ≤ 1)
    (hx : (q : ℝ) * a.1 = px) (hy : (q : ℝ) * a.2.1 = py)
    (hz : (q : ℝ) * a.2.2 = pz) :
    ∃ e : TranslationCode H, translationValue e = a := by
  rcases a with ⟨ax, ay, az⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show (0 : ℤ) < q by omega)
  have hb {r : ℝ} {p : ℤ} (hr : -1 ≤ r ∧ r ≤ 1) (he : (q : ℝ) * r = p) :
      -q ≤ p ∧ p ≤ q := by
    have h1 : -(q : ℝ) ≤ p := by nlinarith [mul_nonneg hqR.le (show 0 ≤ r + 1 by linarith)]
    have h2 : (p : ℝ) ≤ q := by nlinarith [mul_nonneg hqR.le (show 0 ≤ 1 - r by linarith)]
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hbx := hb ⟨ha.1, ha.2.1⟩ hx
  have hby := hb ⟨ha.2.2.1, ha.2.2.2.1⟩ hy
  have hbz := hb ⟨ha.2.2.2.2.1, ha.2.2.2.2.2⟩ hz
  have hmem : (q, px, py, pz) ∈ validTranslations H := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, hbx.1, hbx.2, hby.1, hby.2, hbz.1, hbz.2⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hH⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩,
          Finset.mem_Icc.mpr ⟨by dsimp; omega, by dsimp; omega⟩⟩⟩⟩
  refine ⟨⟨(q, px, py, pz), hmem⟩, ?_⟩
  simp only [translationValue, Prod.mk.injEq]
  exact ⟨(div_eq_iff hqR.ne').mpr (by linarith),
    (div_eq_iff hqR.ne').mpr (by linarith),
    (div_eq_iff hqR.ne').mpr (by linarith)⟩

variable {J : Type*} [Fintype J] [DecidableEq J]

def piecePlanes (f : J → Point3 →L[ℝ] ℝ) : J ⊕ (Fin 3 × Bool) → Point3 →L[ℝ] ℝ :=
  Sum.elim f cubeLinear

def pieceOffsets (b : J → ℝ) (a : Point3) : J ⊕ (Fin 3 × Bool) → ℝ :=
  Sum.elim b (cubeBias a)

def activePieceCells (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (a : Point3) :
    Finset (RealizedAffineCell (piecePlanes f) (pieceOffsets b a)) :=
  Finset.univ.filter (fun σ => (realizedRegion (piecePlanes f) (pieceOffsets b a) σ ∩
    (interior P ∩ unitCube a)).Nonempty)

abbrev PieceCell (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (a : Point3) :=
  ↥(activePieceCells f b P a)

def pieceCellBase (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (a : Point3)
    (σ : PieceCell f b P a) : Point3 := Classical.choose (Finset.mem_filter.mp σ.property).2

theorem pieceCellBase_mem (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (a : Point3)
    (σ : PieceCell f b P a) :
    pieceCellBase f b P a σ ∈ realizedRegion (piecePlanes f) (pieceOffsets b a) σ.val ∩
      (interior P ∩ unitCube a) := Classical.choose_spec (Finset.mem_filter.mp σ.property).2

abbrev EncodedCandidate (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (H : ℕ) :=
  Σ e : TranslationCode H, PieceCell f b P (translationValue e)

def encodedCorner {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : Point3 := translationValue c.1

def encodedBase {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : Point3 := pieceCellBase f b P (translationValue c.1) c.2

def encodedPiece {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : Set Point3 := completePiece P (encodedCorner c) (encodedBase c)

theorem encodedBase_valid {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : encodedBase c ∈ interior P ∩ unitCube (encodedCorner c) :=
  (pieceCellBase_mem f b P _ c.2).2

theorem pieceCell_card_le (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3) (a : Point3) :
    Fintype.card (PieceCell f b P a) ≤ 32 * (Fintype.card J + 7) ^ 3 := by
  rw [Fintype.card_coe]
  have hfilter : (activePieceCells f b P a).card ≤
      Fintype.card (RealizedAffineCell (piecePlanes f) (pieceOffsets b a)) := by
    simpa only [activePieceCells, Finset.card_univ] using Finset.card_filter_le
      (s := (Finset.univ : Finset (RealizedAffineCell (piecePlanes f) (pieceOffsets b a))))
      (p := fun σ => (realizedRegion (piecePlanes f) (pieceOffsets b a) σ ∩ (interior P ∩ unitCube a)).Nonempty)
  have hc := realizedAffineCell_card_le (piecePlanes f) (pieceOffsets b a) 3
    (by norm_num [Point3, Module.finrank_prod])
  apply hfilter.trans (hc.trans ?_)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hb : 2 * (Fintype.card J + 3 * 2) + 1 ≤ 2 * (Fintype.card J + 7) := by omega
  calc
    _ ≤ 4 * (2 * (Fintype.card J + 7)) ^ 3 := by gcongr
    _ = _ := by ring

theorem encodedCandidate_card_le (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (P : Set Point3) (H : ℕ) (hH : 1 ≤ H) :
    Fintype.card (EncodedCandidate f b P H) ≤ 27 * (32 * (Fintype.card J + 7) ^ 3) * H ^ 4 := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _e : TranslationCode H, 32 * (Fintype.card J + 7) ^ 3 :=
      Finset.sum_le_sum fun e _ => pieceCell_card_le f b P (translationValue e)
    _ = (validTranslations H).card * (32 * (Fintype.card J + 7) ^ 3) := by simp
    _ ≤ (rawEncodings H).card * (32 * (Fintype.card J + 7) ^ 3) :=
      Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
    _ = (32 * (Fintype.card J + 7) ^ 3) * H * (2 * H + 1) ^ 3 := by
      rw [rawEncodings_card]
      ring
    _ ≤ _ := candidate_count_bound (32 * (Fintype.card J + 7) ^ 3) H hH

/-- An explicit polynomial-size exponent for the number of concrete codes
when H = 2^L. This is a cardinality estimate, not an enumeration algorithm. -/
theorem encodedCandidate_card_le_pow_two (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (P : Set Point3) (L : ℕ) :
    Fintype.card (EncodedCandidate f b P (2 ^ L)) ≤
      2 ^ (10 + 3 * (Fintype.card J + 7) + 4 * L) := by
  have hn : Fintype.card J + 7 ≤ 2 ^ (Fintype.card J + 7) :=
    (Nat.lt_two_pow_self (n := Fintype.card J + 7)).le
  calc
    _ ≤ 27 * (32 * (Fintype.card J + 7) ^ 3) * (2 ^ L) ^ 4 :=
      encodedCandidate_card_le f b P _ Nat.one_le_two_pow
    _ = (27 * 32) * (Fintype.card J + 7) ^ 3 * (2 ^ L) ^ 4 := by ring
    _ ≤ (2 ^ 10) * (2 ^ (Fintype.card J + 7)) ^ 3 * (2 ^ L) ^ 4 := by
      apply Nat.mul_le_mul_right
      exact Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hn 3)
    _ = _ := by
      rw [← pow_mul, ← pow_add, ← pow_mul, ← pow_add]
      congr 1
      ring

theorem pieceAmbient_cellwise (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (a : Point3) :
    Cellwise (affineCell (piecePlanes f) (pieceOffsets b a)) (interior P ∩ unitCube a) := by
  have hPref : Cellwise (affineCell (piecePlanes f) (pieceOffsets b a)) P := hP.refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inl j), fun x hx j => hx (Sum.inl j)⟩)
  have hint := cellwise_interior _ (affineCell_cover _ _) (affineCell_closure_cellwise _ _) P hPref
  have hcube : Cellwise (affineCell (piecePlanes f) (pieceOffsets b a)) (unitCube a) :=
    (unitCube_cellwise a).refine (by
      intro σ
      exact ⟨fun j => σ (Sum.inr j), fun x hx j => hx (Sum.inr j)⟩)
  exact hint.inter hcube

/-- Choosing another representative of the same active spatial cell does not
change the decoded complete piece. -/
theorem pieceCell_represents (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (a : Point3) (σ : PieceCell f b P a)
    (x : Point3) (hx : x ∈ realizedRegion (piecePlanes f) (pieceOffsets b a) σ.val) :
    completePiece P a x = completePiece P a (pieceCellBase f b P a σ) := by
  have hb := pieceCellBase_mem f b P a σ
  have hA := pieceAmbient_cellwise f b P hP a
  have hsub := hA σ.val.val ⟨_, hb.1, hb.2⟩
  have hc := (realizedRegion_preconnected (piecePlanes f) (pieceOffsets b a) σ.val).subset_connectedComponentIn hb.1 hsub hx
  exact congrArg closure (connectedComponentIn_eq hc).symm

/-- Every component at an encoded translation is represented, even if its
initial base point is an arbitrary real point. This is distinct from proving
that real-valued optimal translations can be replaced by bounded rationals. -/
theorem encodedCandidate_complete_at_code (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) {H : ℕ}
    (e : TranslationCode H) (x : Point3) (hx : x ∈ interior P ∩ unitCube (translationValue e)) :
    ∃ c : EncodedCandidate f b P H, encodedCorner c = translationValue e ∧
      encodedPiece c = completePiece P (translationValue e) x := by
  obtain ⟨σ, hσ⟩ := realizedRegion_cover (piecePlanes f) (pieceOffsets b (translationValue e)) x
  let cell : PieceCell f b P (translationValue e) :=
    ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hσ, hx⟩⟩
  refine ⟨⟨e, cell⟩, rfl, ?_⟩
  exact (pieceCell_represents f b P hP (translationValue e) cell x hσ).symm

/-- A finite cover whose translations already admit codes can be transferred
to the concrete finite candidate type, without increasing its size. -/
theorem encodedCandidate_cover_of_codes {Placement : Type*} [DecidableEq Placement]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (H : ℕ)
    (corner base : Placement → Point3) (O : Finset Placement) (demand : Set Point3)
    (hbase : ∀ c ∈ O, base c ∈ interior P ∩ unitCube (corner c))
    (hcode : ∀ c ∈ O, ∃ e : TranslationCode H, translationValue e = corner c)
    (hcover : Covers (fun c x => x ∈ completePiece P (corner c) (base c)) demand O) :
    ∃ S : Finset (EncodedCandidate f b P H), S.card ≤ O.card ∧
      Covers (fun c x => x ∈ encodedPiece c) demand S := by
  have he (c : O) : ∃ e : EncodedCandidate f b P H,
      encodedPiece e = completePiece P (corner c.val) (base c.val) := by
    obtain ⟨t, ht⟩ := hcode c.val c.property
    have hx : base c.val ∈ interior P ∩ unitCube (translationValue t) :=
      ht.symm ▸ hbase c.val c.property
    obtain ⟨e, _, hp⟩ := encodedCandidate_complete_at_code f b P hP t (base c.val) hx
    exact ⟨e, by simpa only [ht] using hp⟩
  let encode : O → EncodedCandidate f b P H := fun c => Classical.choose (he c)
  have hencode (c : O) := Classical.choose_spec (he c)
  refine ⟨Finset.univ.image encode, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := encode)
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := hcover x hx
    refine ⟨encode ⟨c, hc⟩, Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_univ _, rfl⟩, ?_⟩
    change x ∈ encodedPiece (Classical.choose (he ⟨c, hc⟩))
    rw [hencode ⟨c, hc⟩]
    exact hxc

theorem encodedPiece_connected {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : IsConnected (encodedPiece c) :=
  completePiece_connected _ _ _ (encodedBase_valid c)

theorem encodedPiece_subset {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (hP : IsClosed P) (c : EncodedCandidate f b P H) : encodedPiece c ⊆ P :=
  completePiece_subset_polyhedron P hP _ _

theorem encodedPiece_subset_cube {f : J → Point3 →L[ℝ] ℝ} {b : J → ℝ} {P : Set Point3} {H : ℕ}
    (c : EncodedCandidate f b P H) : encodedPiece c ⊆ unitCube (encodedCorner c) :=
  completePiece_subset_cube _ _ _

theorem encodedCandidate_trace_bound (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ)
    (P : Set Point3) (hP : Cellwise (affineCell f b) P) (H : ℕ) (demand : Set Point3) :
    CubicTraceBound (fun c : EncodedCandidate f b P H => fun x => x ∈ encodedPiece c)
      demand 6912 (Fintype.card J) :=
  completePiece_cubicTraceBound f b P hP encodedCorner encodedBase demand

end SmallCover
