import SmallCover.Draft.PrintedTubes

/-! The contact bound has slack. Even the closed tubes can meet only in the half-radius neighborhood of their common endpoint. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000
open Set Metric
variable {E V : Type} [Fintype E] (H : E → Class → V) {A : Finset Class} {ε : ℝ}
theorem half_clearance (h : RangeOK A ε) :
    SafeWidth (denominator H A ε) (width H A ε:ℝ) (ε/200) := by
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
  change r+4*(96*(r+r)*d^3) ≤ ε/200
  linarith

theorem strict_joint [Numbering (Node E V)] (h : RangeOK A ε) (i j : Wire E A) (z : Space)
    (hi : z ∈ shellTube H A ε i) (hj : z ∈ shellTube H A ε j) (e : i ≠ j) :
    ∃ v, onWire H i v ∧ onWire H j v ∧ near (ε/200) z (position H A ε v) := by
  obtain ⟨x,hx,zx⟩ := width_foot H h i hi
  obtain ⟨y,hy,zy⟩ := width_foot H h j hj
  refine (position_margin H h).common (half_clearance H h)
    (active_ends H A i).1 (active_ends H A i).2 (active_ends H A j).1 (active_ends H A j).2
    (wire_distinct H i) (wire_distinct H j)
    (fun eq => e (wire_names H (Prod.ext eq.1 eq.2))) ?_ hx hy zx zy
  rintro ⟨g,f⟩
  have a := height_step H (wire_step H i)
  rw [g,f] at a
  exact (not_le_of_gt (height_step H (wire_step H j))) a.le


end SmallCover.Draft.Stars
