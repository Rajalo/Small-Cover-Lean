import SmallCover.Draft.ShiftHeights
import SmallCover.Draft.ArrangementCost

/-! Only positive multiplicities start a local solver. Ticket zero gives a real integer origin, even if the rational event sample used to find the face was off the lattice. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse.Template
set_option maxHeartbeats 2200000

open Finset Lattice
variable {J : Type} [Fintype J] (T : Template J) (F : Counter) (H : ℕ)

abbrev Key (J : Type) := Ev J → AffineSign
def multiplicity (k : Key J) := F.count H (T.inequalities H k)
def pick (k : Key J) := sampleLatticeCode F.count H (T.inequalities H k) 0
def live (r : Ev J) := (T.keys r).filter fun k => 0 < T.multiplicity F H k

theorem pick_spec {k : Key J} (h : 0 < T.multiplicity F H k) :
    T.pick F H k ∈ origins H ∧ T.index (T.pick F H k) = k := by
  have z := (sampleLatticeCode_correct F.count F.exactCount H (T.inequalities H k) 0 h).1
  rw [face_codes,mem_filter] at z
  exact z

theorem active_at (r : Ev J) {t} (ht : t ∈ origins H) : T.index t ∈ T.live F H r := by
  rw [live,mem_filter,multiplicity,F.exactCount,face_codes]
  exact ⟨T.key_mem r t,card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,rfl⟩⟩⟩

theorem live_bound (r : Ev J) :
    (T.live F H r).card ≤ 4*(2*(2*Fintype.card J+1)^4+1)^3 :=
  (card_filter_le _ _).trans (T.keys_bound r)

theorem price_live (r : Ev J) (price : Key J → ℕ) :
    (∑ k ∈ T.live F H r, T.multiplicity F H k * price k) =
      ∑ t ∈ origins H, price (T.index t) := by
  rw [← T.price_exact r H price F.count F.exactCount,live,sum_filter]
  apply sum_congr rfl
  intro k _
  change _ = T.multiplicity F H k * price k
  split
  · rfl
  rename_i h
  rw [Nat.eq_zero_of_not_pos h,zero_mul]

variable {H}
theorem locked_size {L : ℕ} (h : H ≤ 2^L) : ∀ x ∈ locks H, x.Bits L := by
  have e : (H:ℤ) ≤ 2^L := by exact_mod_cast h
  have f : 1 ≤ (2:ℤ)^L := one_le_pow₀ (by norm_num)
  intro x hx
  simp only [locks,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> constructor
  all_goals first | (intro i; fin_cases i <;> norm_num; all_goals omega) | (simp <;> omega)

def bounded (T : Template J) (W : ℕ) := (∀ i j, RatBits (T.matrix i j) W) ∧
  ∀ i, RatBits (T.biasE i) W
theorem query_fit {L W : ℕ} (h : H ≤ 2^L) (hb : T.bounded W) (k : Key J) :
    ∀ x ∈ T.inequalities H k, x.Bits (max L (4*W)) := by
  intro x hx
  rcases List.mem_append.mp hx with g|g
  · exact (locked_size h _ g).mono (le_max_left _ _)
  exact (parameterCellRows_bits _ _ _ _ _ hb.1 hb.2 x g).mono (le_max_right _ _)

end SmallCover.Draft.Reuse.Template
