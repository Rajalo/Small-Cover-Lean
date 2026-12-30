import SmallCover.Draft.StarConnectivity
import SmallCover.Draft.TubeCost

/-! Lemma 9 from a rational conforming subdivision. The external algorithm only supplies incidence for the relatively open interfaces. The proof derives union boundary labels and star connectivity. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Events Grid Set Ray
namespace Complex3
variable {I : Type} (T : Complex3 I)
structure Conforming (F : I → Set Space) : Prop where
  large : ∀ i, F i ⊆ T.window
  opened : IsOpen T.window
  cells : ∀ i, IsOpen (T.region i)
  dense : T.window ⊆ closure (⋃ j, T.region j)
  uniform : ∀ i j, ∀ x ∈ T.region j, T.label i j = true ↔ x ∈ F i
  proper : ∀ f, ∃ j, faceNormal (tripleFrame (T.tri f)) j ≠ 0
  compatible : ∀ f g, f ≠ g → commonFaces (T.tri f) (T.tri g) ∧
    faceSet (T.tri f) ≠ faceSet (T.tri g)
  faces : ∀ f, faceSet (T.tri f) ⊆ closure (T.region (T.left f)) ∩ closure (T.region (T.right f))
  incidence : ∃ (m : ℕ) (e : Fin m → Rod), ∀ y ∈ T.window, free e y → ∀ i j, i ≠ j →
    y ∈ closure (T.region i) → y ∈ closure (T.region j) → T.stepAt y i j

theorem Conforming.valid {T : Complex3 I} {F : I → Set Space} (h : T.Conforming F) : T.Valid F := by
  obtain ⟨m,e,meet⟩ := h.incidence
  exact ⟨h.large,h.opened,h.dense,h.uniform,h.proper,h.compatible,h.faces,
    star_of_faces h.opened h.cells h.dense e meet⟩
end Complex3

structure Refinement where
  C : ℕ
  degree : ℕ
  build : ∀ {ι : Type}, List ι → Hulls ι → Run (Complex3 ι)
  correct : ∀ {ι : Type} (ids : List ι) (F : Hulls ι), (∀ i, i ∈ ids) →
    0 < F.den → (build ids F).val.Conforming F.piece
  bound : ∀ {ι : Type} (ids : List ι) (F : Hulls ι) (w : ℕ), (∀ i, i ∈ ids) →
    F.sized w →
    let P := overlayBudget C degree ids.length w
    let r := build ids F
    r.work ≤ P ∧ r.val.walls ≤ P ∧ r.val.tets ≤ P ∧ inputHeight r.val.tri r.work

theorem Hulls.some_width {ι : Type} {F : Hulls ι} (ids : List ι) (all : ∀ i, i ∈ ids)
    (pos : 0 < F.den) : ∃ w, F.sized w := by
  letI : Fintype ι := Fintype.ofList ids all
  let R (i : ι × CornerId × Fin 3) := (F.points i.1 i.2.1 i.2.2).natAbs
  let w := F.den.natAbs + Finset.univ.sup R
  have h : (w:ℤ) ≤ 2^w := by exact_mod_cast (Nat.lt_two_pow_self (n:=w)).le
  refine ⟨w,pos,le_trans ?_ h,fun i k j => le_trans ?_ h⟩
  · unfold w; omega
  have l : R (i,k,j) ≤ Finset.univ.sup R := Finset.le_sup (f:=R) (Finset.mem_univ _)
  change (F.points i k j).natAbs ≤ _ at l
  rw [← Int.natCast_natAbs]
  exact_mod_cast l.trans (Nat.le_add_left _ F.den.natAbs)

def Refinement.toSubdivision (S : Refinement) : Subdivision where
  C := S.C
  degree := S.degree
  build := S.build
  correct ids F all p := (S.correct ids F all p).valid
  written ids F all p := by
    obtain ⟨w,h⟩ := Hulls.some_width ids all p
    exact (S.bound ids F w all h).2.2.2
  bound ids F w all hw := by
    obtain ⟨a,b,c,h⟩ := S.bound ids F w all hw
    refine ⟨a,b,c,fun i u j => ?_⟩
    have v := h i u j
    exact ⟨v.1.trans (pow_le_pow_right₀ (by norm_num) a),
      v.2.trans (pow_le_pow_right₀ (by norm_num) a)⟩

theorem conforming_tubes {E V : Type} [DecidableEq E] [DecidableEq V] [Fintype E]
    {A : Finset Class} (H : E → Class → V) {W : List (Wire E A)} {e : ℚ} {B : ℕ}
    (S : Refinement) (all : ∀ w, w ∈ W) (r : RangeOK A (e:ℝ)) (size : RatBits e B) :
    let p := overlayBudget S.C S.degree W.length (recordWidth B W.length)
    let out := tubeProgram H S.toSubdivision W e B
    Complex3.MeshOf out.val (bodyUnion H W e) ∧
      Triangulated out.val.get (charts '' bodyUnion H W e) ∧
      out.work ≤ thickeningTime S.toSubdivision B W.length ∧ out.val.length ≤ p ∧
      inputHeight out.val.get p := by
  obtain ⟨a,b⟩ := tube_boundary H S.toSubdivision all r B
  exact ⟨a,b,tube_budget H S.toSubdivision all r size⟩

end SmallCover.Draft.Stars
