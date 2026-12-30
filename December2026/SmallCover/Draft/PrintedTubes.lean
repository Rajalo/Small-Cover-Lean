import SmallCover.Draft.HullPrinter

/-! The emitted integer tuples decode exactly to the checked hulls. Numerators, common denominator and number of emitted records have uniform bounds. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

variable {E V : Type} [Fintype E] (H : E → Class → V) {A : Finset Class} {e : ℚ}

theorem step_positive (A : Finset Class) (hp : 0 < (e:ℝ)) :
    0 < unitStep e (activeNodes H A).card := by
  rw [unitStep,d_cast,res_cast]
  have p := (denominator_bound H A hp).1
  have h := resolution_pos hp
  positivity

variable [Numbering (Node E V)]
theorem printed_value (A : Finset Class) (hp : 0 < (e:ℝ)) (u : Node E V)
    (s : Fin 3 → Bool) (k : Fin 3) :
    let m := (activeNodes H A).card
    let x := writeCorner e m (number (activeNodes H A) u) u s
    liftPoint (outputDen e m) x k =
      position H A e u k + if s k then -(width H A e:ℝ) else (width H A e:ℝ) := by
  have hs : (0:ℝ) < unitStep e (activeNodes H A).card := by exact_mod_cast step_positive H A hp
  have hd : (0:ℝ) < denominator H A e := by exact_mod_cast (denominator_bound H A hp).1
  dsimp only [writeCorner,position,liftPoint,width]
  rw [num_cast,← out_cast,outputDen,d_cast]
  split <;> push_cast <;> field_simp <;> ring

theorem printed_limit (h : RangeOK A (e:ℝ)) {u} (hu : u ∈ activeNodes H A)
    (s : Fin 3 → Bool) (k : Fin 3) :
    let m := (activeNodes H A).card
    |writeCorner e m (number (activeNodes H A) u) u s k| ≤ 2*outputDen e m+1 := by
  have a := (position_margin H h).size u hu k
  change |(lattice H A e u k:ℝ)/(denominator H A e:ℝ)| ≤ 2 at a
  have d : (0:ℝ) < denominator H A e := by exact_mod_cast (denominator_bound H A h.hp).1
  rw [abs_div,abs_of_pos d,div_le_iff₀ d] at a
  have b : |lattice H A e u k| ≤ 2 * denominator H A e := by exact_mod_cast a
  have p := step_positive H A h.hp
  dsimp only [writeCorner]
  rw [num_cast,outputDen,d_cast]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos p]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left b p.le).trans (le_of_eq (by ring))
  split <;> norm_num

abbrev CornerId := Bool × (Fin 3 → Bool)
def selectedEnd (w : Wire E A) (b : Bool) :=
  if b then (endpoints H w).1 else (endpoints H w).2
def printHull (e : ℚ) (w : Wire E A) (k : CornerId) :=
  let u := selectedEnd H w k.1
  writeCorner e (activeNodes H A).card (number (activeNodes H A) u) u k.2

theorem printed_hull (h : RangeOK A (e:ℝ)) (w : Wire E A) :
    (realizationOf H h).body w =
      convexHull ℝ (Set.range fun k => liftPoint (outputDen e (activeNodes H A).card)
        (printHull H e w k)) := by
  have f : (fun k => liftPoint (outputDen e (activeNodes H A).card) (printHull H e w k)) =
      extreme (position H A e (endpoints H w).1) (position H A e (endpoints H w).2)
        (width H A e) := by
    funext k j
    change liftPoint _ (writeCorner _ _ _ _ _) j = _
    rw [printed_value H A h.hp (selectedEnd H w k.1) k.2 j]
    simp only [selectedEnd,extreme,Pi.add_apply]
    split <;> rfl
  rw [f]
  exact tube_hull _ _ (width_safe H h).pos.le

omit [Numbering (Node E V)] in
theorem printed_count (A : Finset Class) :
    Fintype.card (Wire E A × CornerId) = (Fintype.card E + Fintype.card E*A.card*12)*16 := by
  simp [Wire,CornerId,Fintype.card_fun]
  ring

end SmallCover.Draft.Stars
