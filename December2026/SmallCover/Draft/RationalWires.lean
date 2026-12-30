import SmallCover.Draft.RoundedTags
import SmallCover.Draft.TaggedCross

/-! The construction on the common rational grid. Only the cardinality of the active vertex list enters the denominator refinement. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {E V : Type} [Fintype E] (H : E → Class → V) (A : Finset Class) {ε : ℝ}

def resolution (ε : ℝ) : ℤ := ⌈100/ε⌉
variable [Numbering (Node E V)]
def lattice (ε : ℝ) (u : Node E V) : TripleZ :=
  jitter (tagScale (activeNodes H A)) (rounded (resolution ε) (nominal ε) u)
    (number (activeNodes H A) u)
def denominator (ε : ℝ) := resolution ε * tagScale (activeNodes H A)
def position (ε : ℝ) (u : Node E V) : Space :=
  liftPoint (denominator H A ε) (lattice H A ε u)

omit [Numbering (Node E V)] in
theorem resolution_pos (hp : 0 < ε) : 0 < resolution ε := by
  exact Int.ceil_pos.mpr (by positivity)
omit [Numbering (Node E V)] in
theorem denominator_bound (hp : 0 < ε) :
    0 < denominator H A ε ∧ denominator H A ε ≤
      resolution ε * (101 * ((2:ℤ) * Fintype.card (Wire E A)+1)^6) := by
  have e := resolution_pos hp
  unfold denominator tagScale
  constructor
  · positivity
  have b : ((activeNodes H A).card:ℤ) ≤ 2 * Fintype.card (Wire E A) := by
    exact_mod_cast active_count H A
  gcongr

theorem rational_embedding (hp : 0 < ε) :
    Embedded H A ε (position H A ε) := by
  have hb := resolution_pos hp
  have hb' : (0:ℝ) < resolution ε := by exact_mod_cast hb
  have h := (div_le_iff₀ hp).mp (Int.le_ceil (100/ε))
  have le : 1/(resolution ε:ℝ) ≤ ε/100 := by
    rw [div_le_iff₀ hb']
    unfold resolution
    linarith
  apply embed_wires
  · intro u k
    exact (tag_near (activeNodes H A) hb (nominal ε) u k).trans le
  exact tag_separate _ hb (rounded _ _)

end SmallCover.Draft.Stars
