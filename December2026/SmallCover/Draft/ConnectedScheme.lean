import SmallCover.Draft.ConnectedRows

/-! Theorem 31 for connected jobs. Output tokens are tied to a legal local solver trace at every nonempty event class and decode to the complete components at every actual translated origin. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template Density
variable {n B M q : ℕ} {E : Fin n → Edge} {P : Set Plane} {η δ c : ℝ}
  {Polygon : Set XY → Prop} {K : RegionClass}

theorem connected_scheme (F : Counter) (O : LineOverlay Polygon) (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler)
    (h : Boundary E P) (inp : Presented E P) (pr : proper E) (co : IsCompact P) (he : EdgeHeight E B)
    (p : 0 < η) (le : η ≤ 1) (m : 0 < M) (a : 8 ≤ η*M) (z : 0 < q) (b : 1 ≤ δ*q)
    (hp : ∀ a, Polygon (tileXY a q P)) :
    let cap := maxRows O n B M q
    let time := localCap O mc n B M q ⌈c/(η/4)^2⌉₊
    ∃ R : Shift M → Book n M q,
    let s := purchase m (score F E B q R)
    (∀ w, generated F O mc B w (η/4) c h inp z hp (R w)) ∧
    costAll F E B q cap (M:=M) (fun _ _ => time) ≤ wholeTime F n B M q cap time ∧
    (∀ w, score F E B q R w < 2^(blockSize (linesSize n M q) (B+M+2) cap)) ∧
    report F E B q cap s (R s) (Good (polyXY P) (1+δ)) (polyXY P)
      (readPart z s (decodeJob E P B q s)) (fun _ => joined (polyXY P)) η := by
  intro cap time
  have g := fun s : Shift M => write_shift F O mc pub ht h inp pr he p le z hp s
  choose R valid size ans using fun s => (g s).2
  refine ⟨R,valid,?_⟩
  refine buy F he m p le a _ _ _ R (fun s => readPart z s (decodeJob E P B q s))
    (fun _ _ => time) (fun w => (g w).1) size ?_ ?_
  · intro w
    exact assemble_parts z b (regular_xy h) (full_frame h co he z w) _ _
      (fun t e => ⟨(ans w t e).1,(ans w t e).2.1⟩)
  intro k u old w t ht'
  obtain ⟨V,hit,cost⟩ := joined_pay z old w t (Classical.choice (scene_cells h pr co he z w t))
  exact ((ans w t ht').2.2 V hit).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr cost) (by positivity))

end SmallCover.Draft.Scheme
