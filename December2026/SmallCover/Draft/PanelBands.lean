import SmallCover.Draft.PanelView

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} {U P : Set Space} {a c : Coord} {b : ℕ}

abbrev Plus (J : Type) := J ⊕ (Fin 3 × Bool)
def fence (j : Fin 3) (l : ℤ) : Row :=
  ⟨fun k => if k = j then 1 else 0,-(l:ℚ)⟩
def spanKey (a c : Coord) (q : Fin 3 × Bool) :=
  fence q.1 (if q.2 then c q.1 else a q.1)

namespace View
variable (V : View J)
def band (L : Finset (Fin 3)) (a c : Coord) : View (Plus J) where
  row := Sum.elim V.row (spanKey a c)
  fallback := .inl V.fallback
  ok σ := V.ok (σ ∘ Sum.inl) && decide (∀ j ∈ L,
    σ (.inr (j,false)) = .positive ∧ σ (.inr (j,true)) = .negative)

abbrev cut (b : ℕ) (a : Coord) :=
  V.band Finset.univ a (fun j => a j + b + 1)
abbrev voxel (a : Coord) := V.cut 0 a
abbrev slab (b : ℕ) (j : Fin 3) (k : ℤ) :=
  V.band {j} (fun _ => k * (b:ℤ)) (fun _ => (k+1) * (b:ℤ))

theorem original (L a c x i) :
    key (V.band L a c).tab.D x (.inl i) = key V.tab.D x i := rfl
theorem side (L a c x j r) :
    key (V.band L a c).tab.D x (.inr (j,r)) =
      affineSign (x j - ((if r then c j else a j:ℤ):ℝ)) := by
  rw [key,Table.D,value]
  cases r <;> fin_cases j <;> simp [View.tab,band,Row.atX,spanKey,fence,sub_eq_add_neg,Fin.sum_univ_succ]

variable {V}
theorem describes.band (h : V.describes U) (L a c) :
    (V.band L a c).describes {x ∈ U | ∀ j ∈ L, (a j:ℝ) < x j ∧ x j < c j} := by
  intro x
  simp only [View.band,Bool.and_eq_true,decide_eq_true_eq,mem_setOf_eq]
  refine and_congr (h x) ?_
  change (∀ j ∈ L, key (V.band L a c).tab.D x (.inr (j,false)) = .positive ∧
    key (V.band L a c).tab.D x (.inr (j,true)) = .negative) ↔ _
  simp only [side, Bool.false_eq_true, if_false,if_true,← AffineSign.holds_iff,
    AffineSign.holds,sub_pos,sub_neg]

theorem describes.cut (h : V.describes U) (b a) :
    (V.cut b a).describes (U ∩ win b a) := by
  simpa [win,Set.setOf_and] using h.band Finset.univ a (fun j => a j + b + 1)
theorem describes.slab (h : V.describes U) (p : 0 < b) (j k) :
    (V.slab b j k).describes (slice U b j k) := by
  have pos : (0:ℝ) < b := by exact_mod_cast p
  have g := h.band {j} (fun _ => k * (b:ℤ)) (fun _ => (k+1) * (b:ℤ))
  have e : {x ∈ U | ∀ i ∈ ({j} : Finset _), ((k*(b:ℤ):ℤ):ℝ) < x i ∧
      x i < (((k+1)*(b:ℤ):ℤ):ℝ)} = slice U b j k := by
    ext x
    simp [slice,lt_div_iff₀ pos,div_lt_iff₀ pos]
  rw [e] at g
  exact g

end View
end SmallCover.Draft.Panels


