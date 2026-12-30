import SmallCover.ComputedCells
import Mathlib.Data.Prod.Lex

/-! Executable deterministic selection from a finite rational point set.
Lexicographic minimum uses the existing finite set; no coordinate grid or
unbounded search is scanned. -/
namespace SmallCover

def rationalPointKey (q : Fin 3 → ℚ) : ℚ ×ₗ ℚ ×ₗ ℚ := toLex (q 0,toLex (q 1,q 2))

def rationalPointFromKey (q : ℚ ×ₗ ℚ ×ₗ ℚ) : Fin 3 → ℚ :=
  ![(ofLex q).1,(ofLex (ofLex q).2).1,(ofLex (ofLex q).2).2]

theorem rationalPointFromKey_key (q : Fin 3 → ℚ) :
    rationalPointFromKey (rationalPointKey q) = q := by
  funext k
  fin_cases k <;> rfl

def chooseRationalPoint (S : Finset (Fin 3 → ℚ)) : Option (Fin 3 → ℚ) :=
  if h : S.Nonempty then
    some (rationalPointFromKey ((S.image rationalPointKey).min' (h.image rationalPointKey)))
  else none

theorem chooseRationalPoint_mem (S : Finset (Fin 3 → ℚ)) (q : Fin 3 → ℚ)
    (h : chooseRationalPoint S = some q) : q ∈ S := by
  unfold chooseRationalPoint at h
  split_ifs at h with hn
  · have he := Option.some.inj h
    obtain ⟨p,hp,hp'⟩ := Finset.mem_image.mp
      ((S.image rationalPointKey).min'_mem (hn.image rationalPointKey))
    rw [← hp',rationalPointFromKey_key] at he
    exact he ▸ hp

theorem chooseRationalPoint_none (S : Finset (Fin 3 → ℚ)) :
    chooseRationalPoint S = none ↔ S = ∅ := by
  by_cases h : S.Nonempty
  · simp [chooseRationalPoint,h,Finset.nonempty_iff_ne_empty.mp h]
  · simp [chooseRationalPoint,h,Finset.not_nonempty_iff_eq_empty.mp h]

end SmallCover
