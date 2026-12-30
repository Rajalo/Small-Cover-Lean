import SmallCover.Imports
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Instances.Irrational
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Card

/-! Sections 4 and 7, in coordinates translated by the grid origin and
measured in grid spacings. Old side b, new side b+1. No finiteness
hypothesis on the number of points, atoms or connected components. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
variable {d : ℕ}
abbrev Pt (d : ℕ) := Fin d → ℝ
abbrev Index (d : ℕ) := Fin d → ℤ
def box (a : Pt d) (l : ℝ) : Set (Pt d) :=
  {x | ∀ i, a i ≤ x i ∧ x i ≤ a i + l}
def win (b : ℕ) (z : Index d) : Set (Pt d) :=
  {x | ∀ i, (z i : ℝ) < x i ∧ x i < z i + (b : ℝ) + 1}
def off (d : ℕ) : Set (Pt d) := {x | ∀ i, (⌊x i⌋ : ℝ) < x i}
def low (a : Pt d) : Index d := fun i => ⌊a i⌋
def pos (x : Pt d) {b : ℕ} (j : Fin d → Fin (b+1)) : Index d :=
  fun i => ⌊x i⌋ - (j i).val
def region (P : Set (Pt d)) (b : ℕ) (z : Index d) (x : Pt d) :=
  closure (connectedComponentIn (interior P ∩ win b z) x)
def batch (P : Set (Pt d)) (b : ℕ) (x : Pt d) : Finset (Set (Pt d)) :=
  Finset.univ.image (fun j : Fin d → Fin (b+1) => region P b (pos x j) x)
def covered (S : Finset (Set (Pt d))) := ⋃ A ∈ S, A
def Good (P : Set (Pt d)) (l : ℝ) (A : Set (Pt d)) : Prop :=
  ∃ (a : Pt d) (U : Set (Pt d)), IsOpen U ∧ IsConnected U ∧ U ⊆ interior P ∧
    U ⊆ box a l ∧ A = closure U

theorem dense_off : Dense (off d) := by
  have h := dense_pi (s := fun _ : Fin d => {x : ℝ | Irrational x}) Set.univ
    (fun _ _ => dense_irrational)
  apply h.mono
  intro x hx i
  exact lt_of_le_of_ne (Int.floor_le _) ((show Irrational (x i) from
    hx i (Set.mem_univ _)).ne_int _).symm

theorem win_open (b : ℕ) (z : Index d) : IsOpen (win b z) := by
  unfold win
  simp only [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

theorem placements {b : ℕ} {x : Pt d} (hx : x ∈ off d) (z : Index d) :
    x ∈ win b z ↔ ∃ j : Fin d → Fin (b+1), pos x j = z := by
  constructor
  · intro h
    have hh (i : Fin d) : z i ≤ ⌊x i⌋ ∧ ⌊x i⌋ < z i + (b : ℤ) + 1 := by
      refine ⟨Int.le_floor.mpr (h i).1.le, Int.floor_lt.mpr ?_⟩
      push_cast
      exact (h i).2
    let j (i : Fin d) : Fin (b+1) := ⟨(⌊x i⌋-z i).toNat, by have := hh i; omega⟩
    refine ⟨j,funext fun i => ?_⟩
    simp only [pos, j]
    have := hh i
    omega
  · rintro ⟨j,rfl⟩ i
    have hv : ((j i).val : ℝ) ≤ b := by exact_mod_cast Nat.le_of_lt_succ (j i).isLt
    simp only [pos, Int.cast_sub, Int.cast_natCast]
    constructor
    · linarith [hx i, Nat.cast_nonneg (α := ℝ) (j i).val]
    · linarith [Int.lt_floor_add_one (x i)]

theorem placement_count (b : ℕ) {x : Pt d} (hx : x ∈ off d) :
    (Set.ncard {z : Index d | x ∈ win b z}) = (b+1)^d := by
  have h : {z : Index d | x ∈ win b z} =
      Set.range (fun j : Fin d → Fin (b+1) => pos x j) :=
    Set.ext fun z => placements hx z
  rw [h, ← Set.image_univ, Set.ncard_image_of_injective]
  · simp [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
  · intro j k hj
    funext i
    have he := congrFun hj i
    simp only [pos] at he
    exact Fin.ext (by omega)

theorem round_box {b : ℕ} {a x : Pt d} (h : x ∈ box a b) :
    x ∈ box (fun i => (low a i : ℝ)) ((b : ℝ)+1) := by
  intro i
  exact ⟨le_trans (Int.floor_le _) (h i).1, by
    simp only [low]; linarith [(h i).2, Int.lt_floor_add_one (a i)]⟩

theorem strict_round {b : ℕ} {a x : Pt d} (h : x ∈ box a b) (hx : x ∈ off d) :
    x ∈ win b (low a) := by
  intro i
  have hz : ⌊a i⌋ ≤ ⌊x i⌋ := Int.floor_mono (h i).1
  have hz' : (⌊a i⌋ : ℝ) ≤ ⌊x i⌋ := by exact_mod_cast hz
  simp only [low]
  exact ⟨by linarith [hx i], by linarith [(h i).2, Int.lt_floor_add_one (a i)]⟩

theorem batch_card (P : Set (Pt d)) (b : ℕ) (x : Pt d) :
    (batch P b x).card ≤ (b+1)^d := by
  unfold batch
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_fun]

theorem batch_good {P : Set (Pt d)} {b : ℕ} {x : Pt d}
    (hx : x ∈ interior P ∩ off d) {A : Set (Pt d)} (ha : A ∈ batch P b x) :
    Good P ((b : ℝ)+1) A := by
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
  have hm : x ∈ interior P ∩ win b (pos x j) := ⟨hx.1, (placements hx.2 _).mpr ⟨j,rfl⟩⟩
  have hs := connectedComponentIn_subset (interior P ∩ win b (pos x j)) x
  refine ⟨fun i => pos x j i, _, (isOpen_interior.inter (win_open b (pos x j))).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hm, hs.trans Set.inter_subset_left, ?_, rfl⟩
  intro y hy i
  exact ⟨((hs hy).2 i).1.le, by linarith [((hs hy).2 i).2]⟩

theorem box_closed (a : Pt d) (l : ℝ) : IsClosed (box a l) := by
  unfold box
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => (isClosed_le continuous_const (continuous_apply i)).inter
    (isClosed_le (continuous_apply i) continuous_const)

/-- Any one chosen point in the open part of an old job identifies a
single benchmark candidate. Every batch meeting this job off the grid
contains that very candidate, including points on the old job boundary. -/
theorem rounded_job {P : Set (Pt d)} {b : ℕ} {A : Set (Pt d)} (ha : Good P b A) :
    ∃ B, A ⊆ B ∧ ∀ x ∈ A, x ∈ interior P ∩ off d → B ∈ batch P b x := by
  obtain ⟨a,U,hu,hc,hp,hb,rfl⟩ := ha
  obtain ⟨y,hy⟩ := hc.nonempty
  have hs : U ⊆ interior P ∩ win b (low a) := by
    intro v hv
    refine ⟨hp hv, ?_⟩
    intro i
    have hlt : (⌊a i⌋ : ℝ) < v i := by
      have ho := hu.mem_nhds hv
      obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp ho
      let w : Pt d := fun k => v k - ε/2
      have hw : w ∈ U := hball (show dist w v < ε from
        (dist_pi_lt_iff hε).mpr fun k => by
          simp only [Real.dist_eq,w]; rw [abs_lt]; constructor <;> linarith)
      have hw' := (hb hw i).1
      simp only [w] at hw'
      linarith [Int.floor_le (a i)]
    exact ⟨hlt, by simp only [low]; linarith [(hb hv i).2, Int.lt_floor_add_one (a i)]⟩
  have hsub := hc.isPreconnected.subset_connectedComponentIn hy hs
  refine ⟨region P b (low a) y, closure_mono hsub, ?_⟩
  intro x hx hxo
  have hxw := strict_round (closure_minimal hb (box_closed _ _) hx) hxo.2
  obtain ⟨j,hj⟩ := (placements hxo.2 _).mp hxw
  refine Finset.mem_image.mpr ⟨j,Finset.mem_univ _,?_⟩
  rw [hj]
  let S := interior P ∩ win b (low a)
  have hm : x ∈ S := ⟨hxo.1,hxw⟩
  have ho : IsOpen (connectedComponentIn S x) :=
    (isOpen_interior.inter (win_open _ _)).connectedComponentIn
  obtain ⟨v,hv,hvu⟩ := mem_closure_iff.mp hx _ ho (mem_connectedComponentIn hm)
  have e : connectedComponentIn S x = connectedComponentIn S y :=
    (connectedComponentIn_eq hv).trans (connectedComponentIn_eq (hsub hvu)).symm
  exact congrArg closure e

theorem covered_mono {S T : Finset (Set (Pt d))} (h : S ⊆ T) : covered S ⊆ covered T :=
  Set.iUnion₂_mono' fun A ha => ⟨A,h ha,Set.Subset.rfl⟩

/-- A saturated run records every pivot and the stopping test.
The benchmark is used in the proof only. -/
inductive Run (P : Set (Pt d)) (b : ℕ) : Finset (Set (Pt d)) → Finset (Set (Pt d)) → Prop
  | done {S} (h : P ⊆ covered S) : Run P b S S
  | step {S T x} (hx : x ∈ interior P ∩ off d) (miss : x ∉ covered S)
      (rest : Run P b (S ∪ batch P b x) T) : Run P b S T

theorem greedy {P : Set (Pt d)} (reg : closure (interior P) = P)
    {b : ℕ} {O : Finset (Set (Pt d))}
    (old : ∀ A ∈ O, Good P b A) (cov : P ⊆ covered O) :
    ∃ T, Run P b ∅ T ∧ P ⊆ covered T ∧ (∀ A ∈ T, Good P ((b : ℝ)+1) A) ∧
      T.card ≤ (b+1)^d * O.card := by
  suffices go : ∀ (R S : Finset (Set (Pt d))), R ⊆ O →
      (∀ A ∈ S, Good P ((b : ℝ)+1) A) → P ⊆ covered S ∪ covered R →
      ∃ T, Run P b S T ∧ P ⊆ covered T ∧ (∀ A ∈ T, Good P ((b : ℝ)+1) A) ∧
        T.card ≤ S.card + (b+1)^d * R.card by
    simpa using go O ∅ (Finset.Subset.refl _) (by simp) (cov.trans Set.subset_union_right)
  intro R
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    intro S hr hs hcov
    by_cases hc : P ⊆ covered S
    · exact ⟨S,.done hc,hc,hs,Nat.le_add_right _ _⟩
    have closed : IsClosed (covered S) := isClosed_biUnion_finset fun A ha => by
      obtain ⟨_,_,_,_,_,_,rfl⟩ := hs A ha
      exact isClosed_closure
    have hn : ¬ interior P ∩ off d ⊆ covered S := by
      intro hn
      exact hc (reg ▸ closure_minimal
        (dense_off.open_subset_closure_inter isOpen_interior |>.trans (closure_minimal hn closed)) closed)
    obtain ⟨x,hx,miss⟩ := Set.not_subset.mp hn
    obtain ⟨A,ha⟩ := Set.mem_iUnion.mp ((hcov (interior_subset hx.1)).resolve_left miss)
    obtain ⟨ha,hxa⟩ := Set.mem_iUnion.mp ha
    obtain ⟨B,hB,hbat⟩ := rounded_job (old A (hr ha))
    let N := S ∪ batch P b x
    have good : ∀ V ∈ N, Good P ((b : ℝ)+1) V := fun V hV =>
      (Finset.mem_union.mp hV).elim (hs V) (batch_good hx)
    have next : P ⊆ covered N ∪ covered (R.erase A) := by
      intro v hv
      rcases hcov hv with hv'|hv'
      · exact Or.inl (covered_mono Finset.subset_union_left hv')
      obtain ⟨C,hC⟩ := Set.mem_iUnion.mp hv'
      obtain ⟨hC,hvC⟩ := Set.mem_iUnion.mp hC
      by_cases he : C = A
      · subst C
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨B,Finset.mem_union_right _ (hbat x hxa hx),hB hvC⟩)
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨C,Finset.mem_erase.mpr ⟨he,hC⟩,hvC⟩)
    obtain ⟨T,ht,hct,hgt,hcard⟩ := ih _ (Finset.erase_ssubset ha) N
      ((Finset.erase_subset _ _).trans hr) good next
    refine ⟨T,.step hx miss ht,hct,hgt,hcard.trans ?_⟩
    have hsize : N.card ≤ S.card + (b+1)^d :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (batch_card P b x) _)
    calc
      _ ≤ S.card + (b+1)^d + (b+1)^d * (R.erase A).card := Nat.add_le_add_right hsize _
      _ = _ := by
        have he := Finset.card_erase_add_one ha
        conv_rhs => rw [← he]
        ring
end SmallCover.Draft.Grid
