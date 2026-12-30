import SmallCover.Draft.PhysicalUnits
import SmallCover.Draft.Local

/-! An open tile in physical coordinates. A single box touching a point inside the tile must pay for this tile, even if it touches only at a corner. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
open Shifts
variable {M q k : ℕ} {s : Shift M} {t : Tile} {x a : Pt 2}

def base (s : Shift M) (t : Tile) : Pt 2 := ![(line s.1 t.1 : ℝ),(line s.2 t.2 : ℝ)]
def within (s : Shift M) (t : Tile) := {x : Pt 2 | ∀ i, base s t i < x i ∧ x i < base s t i + M}
def touch (u : Fin k → Pt 2) (s : Shift M) (t : Tile) :=
  Finset.univ.filter fun j => touches (u j 0) (u j 1) s t

theorem pay (h : x ∈ within s t) (g : x ∈ box a 1) : touches (a 0) (a 1) s t :=
  ⟨⟨lt_of_lt_of_le (h 0).1 (g 0).2,lt_of_le_of_lt (g 0).1 (h 0).2⟩,
    lt_of_lt_of_le (h 1).1 (g 1).2,lt_of_le_of_lt (g 1).1 (h 1).2⟩

theorem axis_tile (j : Fin M) {r : ℝ} (hr : (⌊r⌋:ℝ) < r) :
    ∃ z, (line j z:ℝ) < r ∧ r < line j z + (M:ℝ) := by
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by have := j.isLt; omega)
  let z := ⌊(r-j.val)/M⌋
  have l := (le_div_iff₀ hp).mp (Int.floor_le ((r-j.val)/M))
  have u := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one ((r-j.val)/M))
  have le : (line j z:ℝ) ≤ r := by unfold line z; push_cast; linarith
  exact ⟨z,lt_of_le_of_lt (Int.cast_le.mpr (Int.le_floor.mpr le)) hr,by
    unfold line z; push_cast; linarith⟩

theorem tile_of_off (s : Shift M) (h : x ∈ off 2) : ∃ t, x ∈ within s t := by
  obtain ⟨u,a⟩ := axis_tile s.1 (h 0)
  obtain ⟨v,b⟩ := axis_tile s.2 (h 1)
  refine ⟨(u,v),?_⟩
  intro i
  fin_cases i
  · exact a
  exact b

def pane (N : ℕ) := {x : Pt 2 | ∀ i, 0 < x i ∧ x i < N}

theorem inside_iff (hq : 0 < q) :
    zoom (base s t) hq x ∈ pane (M*q) ↔ x ∈ within s t := by
  have h : (0:ℝ) < q := by positivity
  change (∀ i, 0 < (q:ℝ)*(x i - base s t i) ∧
    (q:ℝ)*(x i - base s t i) < ((M*q:ℕ):ℝ)) ↔ _
  simp only [Nat.cast_mul,mul_comm (M:ℝ) (q:ℝ),mul_pos_iff_of_pos_left h,
    mul_lt_mul_iff_of_pos_left h,sub_pos,sub_lt_iff_lt_add',within,mem_setOf_eq]

theorem pane_open (N : ℕ) : IsOpen (pane N) := by
  simp only [pane,setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_lt continuous_const (continuous_apply i)).inter
      (isOpen_lt (continuous_apply i) continuous_const)

/-- Rounding and coverage for every competitor imply the bound for
the single shift purchased by the algorithm. The choice is independent of the competitor. -/
theorem chosen_ratio {η : ℝ} (hp : 0 < η) (hle : η ≤ 1) (hm : 8 ≤ η*M)
    (D : Finset Tile) (cost : Shift M → Tile → ℕ) (fees : Shift M → ℕ)
    (value : ∀ r, fees r = ∑ i ∈ D, cost r i)
    (u : Fin k → Pt 2)
    (cmp : ∀ r, ∀ i ∈ D, (cost r i:ℝ) ≤ (1+η/4)*(touch u r i).card)
    (best : ∀ r, fees s ≤ fees r) :
    (fees s:ℝ) ≤ (1+η)*k := by
  obtain ⟨r,hr⟩ := global_shift (fun j => u j 0) (fun j => u j 1) (fun _ => D) cost hp hle hm cmp
  rw [← value r,Fintype.card_fin] at hr
  exact le_trans (Nat.cast_le.mpr (best r)) hr

end SmallCover.Draft.Scheme
