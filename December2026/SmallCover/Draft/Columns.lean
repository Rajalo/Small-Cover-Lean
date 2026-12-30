import SmallCover.Imports
import Mathlib.Topology.Instances.Real.Lemmas
/-! Sections 5 and 6. Coordinates here are in mesh units, so the
original unit square has integral side D. Sets of planar demands may be infinite. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft

abbrev Plane := ℝ × ℝ
def Sq (D : ℝ) (u x : Plane) : Prop :=
  u.1 ≤ x.1 ∧ x.1 ≤ u.1 + D ∧ u.2 ≤ x.2 ∧ x.2 ≤ u.2 + D
def Half (D : ℝ) (u x : Plane) : Prop :=
  u.1 ≤ x.1 ∧ x.1 < u.1 + D ∧ u.2 ≤ x.2 ∧ x.2 < u.2 + D
def HasBoxes (D : ℝ) (P : Set Plane) (K : ℕ) : Prop :=
  ∃ u : Fin K → Plane, ∀ x ∈ P, ∃ i, Sq D (u i) x

/-- Each of K intervals modulo one rules out at most one of K+1
equally spaced probes. No integration or genericity assumption is needed. -/
theorem avoid {K : ℕ} (v : Fin K → ℝ) (e w : ℝ)
    (hw : 0 < w) (he : e < w) (hsize : (K + 2 : ℝ) * w ≤ 1) :
    ∃ s : ℝ, 1 - (K + 1 : ℝ) * w ≤ s ∧ s < 1 ∧
      ∀ (i : Fin K) (j : ℤ), ¬ (v i ≤ j + s ∧ j + s ≤ v i + e) := by
  let p (a : Fin (K+1)) := 1 - ((a.val : ℝ) + 1) * w
  have bounds (a : Fin (K+1)) : 1 - (K + 1 : ℝ) * w ≤ p a ∧ p a < 1 := by
    have h : (a.val : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ a.isLt
    dsimp [p]
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) a.val]
  by_contra! h
  have bad (a : Fin (K+1)) := h (p a) (bounds a).1 (bounds a).2
  choose f j hj using bad
  have step {a b : Fin (K+1)} (hab : a < b) : f a ≠ f b := by
    intro hf
    obtain ⟨ha,ha'⟩ := hj a
    obtain ⟨hb,hb'⟩ := hj b
    rw [hf] at ha ha'
    have hgap : (a.val : ℝ) + 1 ≤ b.val := by exact_mod_cast (show a.val+1 ≤ b.val from hab)
    by_cases hle : j b ≤ j a
    · have h' : (j b : ℝ) ≤ j a := by exact_mod_cast hle
      dsimp [p] at ha' hb
      nlinarith [mul_le_mul_of_nonneg_right hgap hw.le]
    · have h' : (j a : ℝ) + 1 ≤ j b := by exact_mod_cast (show j a + 1 ≤ j b by omega)
      nlinarith [(bounds a).2, (bounds b).1, show p a ≤ 1 - w by
        dsimp [p]; nlinarith [Nat.cast_nonneg (α := ℝ) a.val]]
  have inj : Function.Injective f := by
    intro a b hab
    exact le_antisymm (le_of_not_gt fun h' => step h' hab.symm)
      (le_of_not_gt fun h' => step h' hab)
  simpa using Fintype.card_le_of_injective f inj

/-- Reverse trimming, with excess 2r/h = 1/(4K) in the draft. -/
theorem trim {K : ℕ} (hk : 0 < K) (D : ℝ) (X : Set (ℤ × ℤ)) (P : Set Plane)
    (tiles : ∀ z ∈ X, ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
      ((z.1 : ℝ) + a, (z.2 : ℝ) + b) ∈ P)
    (cover : HasBoxes (D + 1 / (4 * K : ℝ)) P K) :
    ∃ u : Fin K → Plane, ∀ z ∈ X, ∃ i, Half D (u i) (z.1, z.2) := by
  obtain ⟨u,hu⟩ := cover
  have hk' : (1 : ℝ) ≤ K := by exact_mod_cast hk
  let w := 1 / (K + 2 : ℝ)
  have hw : 0 < w := by dsimp [w]; positivity
  have he : 1 / (4 * K : ℝ) < w := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hs : (K + 2 : ℝ) * w = 1 := mul_one_div_cancel (by positivity)
  obtain ⟨a,ha,ha',hae⟩ := avoid (fun i => (u i).1 + D) _ _ hw he hs.le
  obtain ⟨b,hb,hb',hbe⟩ := avoid (fun i => (u i).2 + D) _ _ hw he hs.le
  refine ⟨fun i => ((u i).1-a,(u i).2-b), ?_⟩
  intro z hz
  obtain ⟨i,hl,hr,hd,ht⟩ := hu _ (tiles z hz a b (by linarith) ha' (by linarith) hb')
  have h1 := hae i z.1
  have h2 := hbe i z.2
  dsimp at hl hr hd ht h1 h2
  refine ⟨i, ?_⟩
  unfold Half
  dsimp
  refine ⟨by linarith, ?_, by linarith, ?_⟩
  · by_contra! h
    exact h1 ⟨by linarith, by linarith⟩
  · by_contra! h
    exact h2 ⟨by linarith, by linarith⟩

theorem slide {D j : ℤ} {u s x : ℝ}
    (hx : (j : ℝ) ≤ x) (hx' : x ≤ (j : ℝ)+1)
    (hl : u ≤ (j : ℝ) + s) (hr : (j : ℝ) + s < u + D) :
    (⌈u-s⌉ : ℝ) ≤ x ∧ x ≤ (⌈u-s⌉ : ℝ) + D := by
  have hb : ⌈u-s⌉ ≤ j := Int.ceil_le.mpr (by linarith)
  have hr' : j < ⌈u-s⌉ + D := by
    have : (j : ℝ) < (⌈u-s⌉ : ℝ) + D := by linarith [Int.le_ceil (u-s)]
    exact_mod_cast this
  exact ⟨le_trans (by exact_mod_cast hb) hx,
    le_trans hx' (by exact_mod_cast (show j + 1 ≤ ⌈u-s⌉ + D by omega))⟩

/-- The column hypothesis is satisfied by a grid-column representation
of the uncut region with surviving right-half samples. Boundaries are
included using closure, even when x is integral. -/
def PreservesColumns (P Q : Set Plane) : Prop :=
  Q ⊆ P ∧ P ⊆ closure {x : Plane | ∃ j : ℤ, (j : ℝ) ≤ x.1 ∧ x.1 ≤ (j : ℝ)+1 ∧
    ∀ s : ℝ, 1/2 < s → s < 1 → ((j : ℝ)+s,x.2) ∈ Q}

theorem restore {P Q : Set Plane} (hc : PreservesColumns P Q) (D : ℤ) (K : ℕ) :
    HasBoxes D Q K ↔ HasBoxes D P K := by
  constructor
  · rintro ⟨u,hu⟩
    let w := 1 / (2 * (K + 2 : ℝ))
    have hw : 0 < w := by dsimp [w]; positivity
    have hw' : 2 * (K+2 : ℝ) * w = 1 := mul_one_div_cancel (by positivity)
    obtain ⟨s,hs,hs',he⟩ := avoid (fun i => (u i).1 + D) 0 w hw hw (by linarith)
    let v (i : Fin K) : Plane := (⌈(u i).1-s⌉,(u i).2)
    have closed : IsClosed {x | ∃ i, Sq D (v i) x} := by
      simp only [Set.setOf_exists]
      exact isClosed_iUnion_of_finite fun _ =>
        (isClosed_le continuous_const continuous_fst).inter
         ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le continuous_const continuous_snd).inter
           (isClosed_le continuous_snd continuous_const)))
    refine ⟨v, show P ⊆ {x | ∃ i, Sq D (v i) x} from hc.2.trans (closure_minimal ?_ closed)⟩
    rintro x ⟨j,hj,hj',surv⟩
    obtain ⟨i,hl,hr,hd,ht⟩ := hu _ (surv s (by linarith) hs')
    have hne := he i j
    dsimp at hl hr hne
    have hlt : (j : ℝ)+s < (u i).1 + D := lt_of_le_of_ne hr
      (fun h => hne ⟨h.ge, by linarith⟩)
    exact ⟨i, (slide hj hj' hl hlt).1, (slide hj hj' hl hlt).2, hd, ht⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,fun x hx => hu x (hc.1 hx)⟩

/-- Channel coordinates scaled by 16(m+1) within the column. -/
theorem channel_offsets (m i j : ℕ) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ m) :
    0 < 4*i-1 ∧ 4*i+1 < 4*j-1 ∧ 4*j+1 < 4*(m+1) := by omega

theorem exact_side_decision {K opt count : ℕ} (hk : 0 < K) (h : opt ≤ count)
    (happrox : (count : ℝ) ≤ (1 + 1/(2*K : ℝ)) * opt) : count ≤ K ↔ opt ≤ K := by
  refine ⟨fun hc => le_trans h hc, fun ho => ?_⟩
  have he : (1 + 1/(2*K : ℝ)) * K = K + 1/2 := by
    have hn : (K : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hlt : (count : ℝ) < (K : ℝ) + 1 := by
    have h' : (opt : ℝ) ≤ K := by exact_mod_cast ho
    linarith [mul_le_mul_of_nonneg_left h' (show 0 ≤ 1 + 1/(2*K : ℝ) by positivity)]
  have : count < K+1 := by exact_mod_cast hlt
  omega
end SmallCover.Draft
