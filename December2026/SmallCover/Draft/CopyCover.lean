import SmallCover.Draft.FanProgram
import SmallCover.Draft.Gap

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Transfer
set_option maxHeartbeats 2000000

open Set Grid Events

variable {E V : Type} {A : Finset Class} {H : E → Class → V} {n r : ℕ}
def many (r : ℕ) (H : E → Class → V) : Fin r × E → Class → Fin r × V :=
  fun z c => (z.1,H z.2 c)
theorem copy_up (r) (h : budgetVC H A n) : budgetVC (many r H) A (r*n) := by
  obtain ⟨S,m,t⟩ := h
  let f : Fin r × Vertex A V → Vertex A (Fin r × V) := fun z => (z.2.1,z.1,z.2.2)
  refine ⟨(Finset.univ ×ˢ S).image f,?_,Finset.card_image_le.trans ?_⟩
  · rintro ⟨i,e⟩
    obtain ⟨j,g⟩ := m e
    exact ⟨j,Finset.mem_image.mpr ⟨(i,j,H e j),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,g⟩,rfl⟩⟩
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ t

theorem copy_down (pos : 0 < r) (h : budgetVC (many r H) A n) : budgetVC H A (n/r) := by
  obtain ⟨S,m,t⟩ := h
  let name : Vertex A (Fin r × V) → Fin r := fun z => z.2.1
  let part := fun i : Fin r => S.filter (fun z => name z = i)
  have eq : S.card = ∑ i, (part i).card :=
    Finset.card_eq_sum_card_fiberwise (f:=name) (fun _ _ => Finset.mem_univ _)
  have small : ∃ i, (part i).card ≤ n/r := by
    by_contra! neg
    have g := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => Nat.succ_le_of_lt (neg i))
    rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,Fintype.card_fin,← eq] at g
    have k := Nat.le_div_iff_mul_le pos |>.mpr ((Nat.mul_comm _ _).le.trans (g.trans t))
    omega
  obtain ⟨i,l⟩ := small
  let erase : Vertex A (Fin r × V) → Vertex A V := fun z => (z.1,z.2.2)
  refine ⟨(part i).image erase,?_,Finset.card_image_le.trans l⟩
  intro e
  obtain ⟨j,g⟩ := m (i,e)
  exact ⟨j,Finset.mem_image.mpr ⟨(j,i,H e j),Finset.mem_filter.mpr ⟨g,rfl⟩,rfl⟩⟩

theorem cost_pos [Nonempty E] (h : budgetVC H A n) : 1 ≤ n := by
  obtain ⟨S,g,t⟩ := h
  obtain ⟨e⟩ := ‹Nonempty E›
  obtain ⟨_,k⟩ := g e
  exact (Finset.card_pos.mpr ⟨_,k⟩).trans_le t

theorem amplify_count {α β : ℝ} (gap : α < β) (k : ℕ) :
    ∃ r : ℕ, 0 < r ∧ ∀ q n : ℕ, 1 ≤ n → (q:ℝ) ≤ α*((r*n+3*k:ℕ):ℝ) →
      ((q/r:ℕ):ℝ) < β*n := by
  obtain ⟨r,p,b⟩ := replicated_gap α β k gap
  refine ⟨r,p,fun q n hn h => ?_⟩
  have t : (∑ _i : Fin r, ((q/r:ℕ):ℝ)) ≤ α*((r:ℝ)*n+3*k) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast at h
    refine le_trans ?_ h
    exact_mod_cast Nat.mul_div_le q r
  obtain ⟨_,e⟩ := b n (by exact_mod_cast hn) (fun _ => q/r) t
  exact e

def classes (m : ℕ) : Finset Class := Fintype.piFinset fun _ => Finset.range m
theorem count_classes (m) : (classes m).card = m^3 := by simp [classes]
def countAxis (ε : ℝ) := ⌊1/(8*ε)⌋₊+1
def colors (ε : ℝ) := classes (countAxis ε)
def threshold (k : ℕ) := (k:ℝ)/2-1+1/(2*k)

theorem valid_colors {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1/16) :
    RangeOK (colors ε) ε ∧ (colors ε).Nonempty ∧
    (colors ε).card = (countAxis ε)^3 ∧ 4 ≤ (colors ε).card := by
  have h : 2 ≤ ⌊1/(8*ε)⌋₊ := by
    rw [Nat.le_floor_iff (by positivity)]
    push_cast
    rw [le_div_iff₀ (by positivity)];linarith
  have p : 3 ≤ countAxis ε := by unfold countAxis;omega
  have w := count_classes (countAxis ε)
  have z : 4 ≤ (colors ε).card := by
    rw [colors,w]
    exact le_trans (by decide : 4 ≤ (3:ℕ)^3) (Nat.pow_le_pow_left p 3)
  refine ⟨⟨hp,he,?_⟩,Finset.card_pos.mp (by omega),w,z⟩
  intro a ha i
  have u := Finset.mem_range.mp (Fintype.mem_piFinset.mp ha i)
  exact (show (a i:ℝ) ≤ (⌊1/(8*ε)⌋₊:ℝ) by
    exact_mod_cast Nat.le_of_lt_succ u).trans (Nat.floor_le (by positivity))

end SmallCover.Draft.Stars.Transfer

