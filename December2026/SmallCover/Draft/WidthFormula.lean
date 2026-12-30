import SmallCover.Draft.LatticeClearance

/-! A single explicit rational tube radius. Its reciprocal is a polynomial in the resolution and number of active nodes. No search over forbidden contacts is required. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric
variable {E V : Type} [Fintype E] (H : E → Class → V) {A : Finset Class} {ε : ℝ}

def widthDen (A : Finset Class) (ε : ℝ) : ℤ :=
  2000 * resolution ε * denominator H A ε ^ 3
def width (A : Finset Class) (ε : ℝ) : ℚ := 1 / (widthDen H A ε:ℚ)

theorem width_den_bound (A : Finset Class) (hp : 0 < ε) :
    0 < widthDen H A ε ∧ widthDen H A ε ≤
    2000 * resolution ε * (resolution ε * (101 * ((2:ℤ)*Fintype.card (Wire E A)+1)^6))^3 := by
  obtain ⟨e,g⟩ := denominator_bound H A hp
  have b := resolution_pos hp
  unfold widthDen
  constructor
  · positivity
  gcongr

theorem width_safe (h : RangeOK A ε) :
    SafeWidth (denominator H A ε) (width H A ε:ℝ) (ε/100) := by
  let b : ℝ := resolution ε
  let d : ℝ := denominator H A ε
  let r : ℝ := width H A ε
  have hd : 1 ≤ d := by
    unfold d
    exact_mod_cast (show (1:ℤ) ≤ denominator H A ε from (denominator_bound H A h.hp).1)
  have hd' : 0 < d := by linarith
  have hb : 0 < b := by unfold b; exact_mod_cast resolution_pos h.hp
  have formula : r = 1/(2000*b*d^3) := by simp [r,d,b,width,widthDen]
  have hr : 0 < r := by rw [formula]; positivity
  have t : 2000*r*d^3 = 1/b := by rw [formula]; field_simp; ring
  have lim : 1/b ≤ ε/100 := by
    rw [div_le_iff₀ hb]
    have lo : 100 ≤ b * ε := (div_le_iff₀ h.hp).mp (Int.le_ceil _)
    linarith
  have hm : r ≤ r*d^3 := le_mul_of_one_le_right hr.le (one_le_pow₀ hd)
  change SafeWidth _ r _
  constructor
  · exact hr
  · linarith
  · change 96*(r+r)*d^3 < 1/2
    linarith [h.he]
  change r+4*(96*(r+r)*d^3) ≤ ε/100
  linarith

variable [Numbering (Node E V)]
theorem position_margin (h : RangeOK A ε) :
    Margin (activeNodes H A) (position H A ε) (denominator H A ε) := by
  have em := rational_embedding H A h.hp
  apply tag_margin (activeNodes H A) (resolution_pos h.hp) (rounded _ _)
  intro u hu j
  have endpt : ∃ w : Wire E A, onWire H w u := by
    rcases Finset.mem_union.mp hu with g|g
    · obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp g
      exact ⟨w,Or.inl rfl⟩
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp g
    exact ⟨w,Or.inr rfl⟩
  obtain ⟨w,hw⟩ := endpt
  have b := nominal_extent h w hw j
  have c := abs_le.mp (em.perturb u j)
  change |position H A ε u j| ≤ 2
  rw [abs_le]
  constructor <;> linarith [h.he,b.1,b.2]

theorem width_foot (h : RangeOK A ε) (w : Wire E A) {x : Space}
    (hx : x ∈ cthickening (width H A ε:ℝ) (axis H (position H A ε) w)) :
    ∃ y ∈ axis H (position H A ε) w, near (width H A ε) x y := by
  rw [axis, (isCompact_segment _ _).cthickening_eq_biUnion_closedBall (width_safe H h).pos.le] at hx
  obtain ⟨y,g,e⟩ := mem_iUnion₂.mp hx
  exact ⟨y,g,dist_near (mem_closedBall.mp e)⟩

end SmallCover.Draft.Stars
