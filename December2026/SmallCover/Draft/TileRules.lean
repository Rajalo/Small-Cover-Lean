import SmallCover.Draft.ShiftForms
import SmallCover.Draft.SweepResult

/-! Demand and candidate windows are exactly predicates on the moving sign vector. Grid boundaries are kept for closed squares. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData
variable {n N M q H : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t : RawTranslation}

def strictRule (lo hi : Fin 2 → ↥(cuts N q)) (σ : Template.Label (Lines n N q)) :=
  ∀ i, σ (.inr (i,lo i)) = .positive ∧ σ (.inr (i,hi i)) = .negative

theorem strict_iff (lo hi : Fin 2 → ↥(cuts N q)) (p : Param) (x : XY) :
    strictRule lo hi (readSigns (moving E s N M q H) p x) ↔
      ∀ i, ((lo i).val:ℝ) < x i ∧ x i < (hi i).val := by
  simp only [strictRule,grid_value,← AffineSign.holds_iff,AffineSign.holds,
    sub_pos,sub_neg]

def demandRule (E : Fin n → Edge) (P : Set Plane) (σ : Template.Label (Lines n N q)) :=
  interiorRule E P σ ∧ strictRule (fun _ => ⟨0,by simp [cuts]; omega⟩)
    (fun _ => ⟨N,by simp [cuts]⟩) σ

def jobRule (E : Fin n → Edge) (P : Set Plane) (r : Fin ((N+q)^2))
    (σ : Template.Label (Lines n N q)) :=
  interiorRule E P σ ∧ strictRule (fun i => ⟨_,(anchor_bounds r i).1⟩)
    (fun i => ⟨_,(anchor_bounds r i).2⟩) σ

theorem demand_exact (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q) :
    (moving E s N M q H).cut (rawTranslationPoint t) (demandRule E P) =
      interior (tileXY (shiftAt s M t) q P) ∩ district N := by
  ext x
  change demandRule E P (readSigns _ _ x) ↔ _ ∧ _
  rw [demandRule,inside_local s h pr a hp hq,strict_iff]
  simp [district]

theorem job_exact (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q) (r : Fin ((N+q)^2)) :
    (moving E s N M q H).cut (rawTranslationPoint t) (jobRule E P r) =
      interior (tileXY (shiftAt s M t) q P) ∩ win q (anchor N q r) := by
  ext x
  change jobRule E P r (readSigns _ _ x) ↔ _ ∧ _
  rw [jobRule,inside_local s h pr a hp hq,strict_iff]
  simp [win]

end SmallCover.Draft.Reuse
