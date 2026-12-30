import SmallCover.Draft.MomentVolume

/-! Two reserved labels witness affine independence of triples. Only endpoints need labels, including when the type of nominal nodes is infinite. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {N : Type}
structure Separate (s : Finset N) (p : N → Space) : Prop where
  cut : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ∀ d ∈ s, b ≠ a → d ≠ a → d ≠ b → d ≠ c →
    ∃ z : Space, vol (p a) (p b) z (p c) = 0 ∧ vol (p a) (p b) z (p d) ≠ 0

/-- All separation arguments are parametric in the labeling. -/
class Numbering (α : Type) where
  label : Finset α → α → ℤ
  bound : ∀ s u, 0 ≤ label s u ∧ label s u ≤ s.card
  pos : ∀ s u, u ∈ s → 0 < label s u
  apart : ∀ s u v, u ∈ s → v ∈ s → u ≠ v → label s u ≠ label s v

variable [Numbering N]
def number (s : Finset N) (u : N) : ℤ := Numbering.label s u
theorem number_bound (s : Finset N) (u) :
    0 ≤ number s u ∧ number s u ≤ s.card := Numbering.bound s u
theorem number_pos {s : Finset N} {u} (h : u ∈ s) : 0 < number s u := Numbering.pos s u h
theorem number_ne {s : Finset N} {u v} (a : u ∈ s) (b : v ∈ s) (h : u ≠ v) :
    number s u ≠ number s v := Numbering.apart s u v a b h

def tagScale (s : Finset N) : ℤ := 101*((s.card:ℤ)+1)^6
omit [Numbering N] in
theorem scale_gt (s : Finset N) : (s.card:ℤ)^6 < tagScale s := by
  unfold tagScale
  have e : (s.card:ℤ)^6 < ((s.card:ℤ)+1)^6 := by gcongr; omega
  linarith [show (0:ℤ) ≤ ((s.card:ℤ)+1)^6 by positivity]
def tagged (s : Finset N) (B : ℤ) (f : N → TripleZ) (u : N) : Space :=
  liftPoint (B*tagScale s) (jitter (tagScale s) (f u) (number s u))

theorem tag_separate (s : Finset N) {B : ℤ} (hb : 0 < B) (f : N → TripleZ) :
    Separate s (tagged s B f) := by
  have pos : 0 < B*tagScale s := by unfold tagScale; positivity
  constructor
  intro a ha b hb' c hc d hd ba da db dc
  by_cases hh : c = a ∨ c = b
  · refine ⟨liftPoint (B*tagScale s) (jitter (tagScale s) 0 0),?_,?_⟩
    · rcases hh with rfl|rfl
      · exact vol_left ..
      exact vol_second ..
    apply scale_volume pos
    exact jitter_volume (scale_gt s) ⟨number_bound s a,number_bound s b,
      ⟨le_rfl,by positivity⟩,number_bound s d,number_ne hb' ha ba,
      (number_pos ha).ne,number_ne hd ha da,(number_pos hb').ne,number_ne hd hb' db,
      (number_pos hd).ne'⟩ _ _ _ _
  push_neg at hh
  refine ⟨tagged s B f c,vol_third ..,?_⟩
  apply scale_volume pos
  exact jitter_volume (scale_gt s) ⟨number_bound s a,number_bound s b,
    number_bound s c,number_bound s d,number_ne hb' ha ba,number_ne hc ha hh.1,
    number_ne hd ha da,number_ne hc hb' hh.2,number_ne hd hb' db,number_ne hd hc dc⟩ _ _ _ _

end SmallCover.Draft.Stars
