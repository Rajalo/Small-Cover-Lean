import SmallCover.LocalEncodedBudget
import SmallCover.RationalPlaneBits

/-! Lemma 4. The encoded minimum attains the minimum against every finite family of real complete pieces. No upper bound on the number or extent of competing cubes is assumed. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Events
set_option maxRecDepth 1200
set_option maxHeartbeats 2200000

open Set
variable {J : Type*} [Fintype J] [DecidableEq J]
abbrev localD (P : Set Point3) := closure (interior P ∩ interior (unitCube 0))
abbrev feasibleAt (P : Set Point3) (O : Finset (Point3 × Point3)) :=
  (∀ p ∈ O, p.2 ∈ interior P ∩ unitCube p.1) ∧
  Covers (fun p x => x ∈ completePiece P p.1 p.2) (localD P) O

omit [Fintype J] [DecidableEq J] in
theorem bounded_rational {H : ℕ} (e : TranslationCode H) :
    ∃ q x y z : ℤ, 1 ≤ q ∧ q ≤ H ∧ |x| ≤ q ∧ |y| ≤ q ∧ |z| ≤ q ∧
      translationValue e = ((x:ℝ)/q,(y:ℝ)/q,(z:ℝ)/q) := by
  obtain ⟨l,u⟩ := translationCode_denominator e
  have h : -e.val.1 ≤ e.val.2.1 ∧ e.val.2.1 ≤ e.val.1 ∧
      -e.val.1 ≤ e.val.2.2.1 ∧ e.val.2.2.1 ≤ e.val.1 ∧
      -e.val.1 ≤ e.val.2.2.2 ∧ e.val.2.2.2 ≤ e.val.1 := (Finset.mem_filter.mp e.property).2
  obtain ⟨xl,xu,yl,yu,zl,zu⟩ := h
  exact ⟨e.val.1,e.val.2.1,e.val.2.2.1,e.val.2.2.2,l,u,abs_le.mpr ⟨xl,xu⟩,
    abs_le.mpr ⟨yl,yu⟩,abs_le.mpr ⟨zl,zu⟩,rfl⟩

theorem minimum_code (A : Matrix J (Fin 3) ℤ) (b : J → ℤ)
    (f : J → Point3 →L[ℝ] ℝ) (hf : spatialMatrix f = realMatrix A)
    (P : Set Point3) (hp : Cellwise (affineCell f (fun j => (b j:ℝ))) P)
    (B : ℕ) (ha : ∀ j k, |A j k| ≤ (2:ℕ)^B) :
    let H := candidateDenominator (Fintype.card J) B
    ∃ O : Finset (Point3 × Point3), feasibleAt P O ∧
      (∀ Q, feasibleAt P Q → O.card ≤ Q.card) ∧ O.card ≤ localBudget (Fintype.card J) ∧
      ∀ p ∈ O, ∃ q x y z : ℤ, 1 ≤ q ∧ q ≤ H ∧ |x| ≤ q ∧ |y| ≤ q ∧ |z| ≤ q ∧
        p.1 = ((x:ℝ)/q,(y:ℝ)/q,(z:ℝ)/q) := by
  intro H
  have init : ∃ Q, feasibleAt P Q := by
    obtain ⟨S,_,hs,cv⟩ := local_demand_completePiece_cover f _ P hp 0
    refine ⟨S.image (fun x => (0,x)),?_,?_⟩
    · intro p h
      obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
      exact hs x hx
    · intro x hx
      obtain ⟨y,hy,h⟩ := cv x hx
      exact ⟨(0,y),Finset.mem_image_of_mem _ hy,h⟩
  let sizes (k : ℕ) := ∃ Q, feasibleAt P Q ∧ Q.card = k
  have hn : ∃ k, sizes k := by obtain ⟨Q,hQ⟩ := init; exact ⟨_,Q,hQ,rfl⟩
  obtain ⟨Q,⟨hq,cv⟩,eq⟩ := Nat.find_spec hn
  let R := Q.filter fun p => (unitCube p.1 ∩ unitCube 0).Nonempty
  have hR : feasibleAt P R := by
    refine ⟨fun p h => hq p (Finset.mem_filter.mp h).1,?_⟩
    intro x hx
    obtain ⟨p,hs,h⟩ := cv x hx
    have hc : x ∈ unitCube 0 :=
      closure_minimal (inter_subset_right.trans interior_subset) (unitCube_closed _) hx
    exact ⟨p,Finset.mem_filter.mpr ⟨hs,x,completePiece_subset_cube _ _ _ h,hc⟩,h⟩
  obtain ⟨T,ht,ct⟩ := normalized_encoded_budget A b f hf P hp B ha Prod.fst Prod.snd R
    (fun _ g => (Finset.mem_filter.mp g).2) hR.1 hR.2
  let pair := fun e : EncodedCandidate f (fun j => (b j:ℝ)) P H => (encodedCorner e,encodedBase e)
  have hle := Finset.card_image_le (f:=pair) (s:=T)
  refine ⟨T.image pair,⟨?_,?_⟩,?_,hle.trans (ht.trans (min_le_left _ _)),?_⟩
  · intro p h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
    exact encodedBase_valid e
  · intro x hx
    obtain ⟨e,he,h⟩ := ct x hx
    exact ⟨_,Finset.mem_image_of_mem pair he,h⟩
  · intro O ho
    have m : Nat.find hn ≤ O.card := Nat.find_min' hn ⟨O,ho,rfl⟩
    have sub : R ⊆ Q := Finset.filter_subset _ _
    exact hle.trans ((ht.trans (min_le_right _ _)).trans ((Finset.card_le_card sub).trans (eq.le.trans m)))
  · intro p h
    obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp h
    exact bounded_rational (H:=H) e.1

theorem code_polynomial (n B : ℕ) :
    let k := 32*(n+7)^3
    let m := n+6*(k+1)
    let d := 3*k
    2*candidateDenominator n B =
      2 ^ ((d+1)*((d+1)+(2*(2*m+1)^8+2*d+2)+2*(8*B+7))+1) := by
  dsimp only [candidateDenominator,localCandidateExponent,eventRealizationExponent,localBudget]
  rw [pow_succ 2, mul_comm]

end SmallCover.Draft.Events
