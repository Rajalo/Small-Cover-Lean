import SmallCover.Draft.PanelSection

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
variable (V : View J)
def exactBands (b : ℕ) (d : Fin 3) := Finset.univ.image fun g : V.Part =>
  (⌊(V.hull g).inf' (V.nonempty g) (fun i => i.val d)/(b:ℚ)⌋,
   ⌈(V.hull g).sup' (V.nonempty g) (fun i => i.val d)/(b:ℚ)⌉)

theorem endpoints (b d) : V.intervals b d = V.exactBands b d := by
  unfold intervals exactBands
  apply Finset.image_congr
  intro g _
  let f := fun i : V.Node => i.val d
  let L := (V.hull g).inf' (V.nonempty g) f
  let R := (V.hull g).sup' (V.nonempty g) f
  have u : V.lowEnd g d = (L:ℝ) := by
    obtain ⟨i,m,e⟩ := Finset.exists_mem_eq_inf' (V.nonempty g) f
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun j q => ?_)
    · rw [show L = f i from e]
      exact Finset.inf'_le (fun t => V.tab.point t d) m
    change (L:ℝ) ≤ (f j:ℝ)
    exact_mod_cast (show L ≤ f j from Finset.inf'_le f q)
  have v : V.highEnd g d = (R:ℝ) := by
    obtain ⟨i,m,e⟩ := Finset.exists_mem_eq_sup' (V.nonempty g) f
    refine le_antisymm (Finset.sup'_le _ _ fun j q => ?_) ?_
    · change (f j:ℝ) ≤ (R:ℝ)
      exact_mod_cast (show f j ≤ R from Finset.le_sup' f q)
    rw [show R = f i from e]
    exact Finset.le_sup' (fun t => V.tab.point t d) m
  change (⌊V.lowEnd g d/(b:ℝ)⌋,⌈V.highEnd g d/(b:ℝ)⌉) = (⌊L/(b:ℚ)⌋,⌈R/(b:ℚ)⌉)
  rw [u,v,← Rat.floor_cast (α:=ℝ) (L/(b:ℚ)),← Rat.ceil_cast (α:=ℝ) (R/(b:ℚ))]
  simp

/-! The degree is independent of the accuracy and the solid's diameter. -/
theorem uniform : ∃ d : ℕ, ∀ n b : ℕ, releaseCost n b ≤ (n+2)^d*b^6*lg b := by
  let c := Major.num (id : ℕ → ℕ)
  have a := Major.self (id : ℕ → ℕ)
  have t {f : ℕ → ℕ} (z : Major id f) : Major id (fun i => cap (f i)) :=
    (c 4).mul ((((c 2).mul (z.add (c 6))).add (c 1)).pow 3)
  have u : Major id units := (c 10).add ((c (19^3*8)).mul ((c 3).add ((t a).pow 2)))
  have w : Major id words := ((c 4096).mul ((a.add (c 20)).pow 2)).mul
    (((t (a.add (c 12))).add (c 1)).pow 8)
  obtain ⟨d,h⟩ := (c 29).mul ((w.mul u).mul ((u.add (c 6)).add (c 1)))
  exact ⟨d,fun n b => (release_shape n b).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h n)))⟩

end View
end SmallCover.Draft.Panels
