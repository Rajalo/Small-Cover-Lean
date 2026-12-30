import SmallCover.Draft.Planar
import Mathlib.Topology.Instances.Irrational

/-! Recover the entire closed local demand from the marked open cells, including points on the interior grid lines. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
set_option maxHeartbeats 2200000

open Set
def openTile (N : ℕ) : Set Plane := Ioo (0:ℝ) N ×ˢ Ioo (0:ℝ) N

theorem find_index {x : ℝ} {N : ℕ} (a : x ∈ Ioo (0:ℝ) N) (b : Irrational x) :
    ∃ i < N, (i:ℝ) < x ∧ x < (i:ℝ)+1 := by
  have h : (⌊x⌋₊:ℝ) < x :=
    lt_of_le_of_ne (Nat.floor_le a.1.le) (b.ne_nat _).symm
  exact ⟨⌊x⌋₊,by exact_mod_cast (h.trans a.2),h,Nat.lt_floor_add_one x⟩

theorem cell_in_tile {x : Plane} {i j N : ℕ} (hi : i < N) (hj : j < N) (h : cell i j x) :
    x ∈ openTile N := by
  have a : (i:ℝ)+1 ≤ N := by exact_mod_cast hi
  have b : (j:ℝ)+1 ≤ N := by exact_mod_cast hj
  exact ⟨⟨lt_of_le_of_lt (by positivity) h.1,h.2.1.trans_le a⟩,
    ⟨lt_of_le_of_lt (by positivity) h.2.2.1,h.2.2.2.trans_le b⟩⟩

theorem tile_closure (P : Set Plane) (N : ℕ) :
    closure (openDemand (interior P) N) = closure (interior P ∩ openTile N) := by
  apply le_antisymm
  · apply closure_mono
    rintro x ⟨h,i,hi,j,hj,e⟩
    exact ⟨h,cell_in_tile hi hj e⟩
  apply closure_minimal _ isClosed_closure
  have op : IsOpen (interior P ∩ openTile N) := isOpen_interior.inter (isOpen_Ioo.prod isOpen_Ioo)
  apply ((dense_irrational.prod dense_irrational).open_subset_closure_inter op).trans
  apply closure_mono
  rintro x ⟨⟨hp,x1,x2⟩,a,b⟩
  obtain ⟨i,l,e⟩ := find_index x1 a
  obtain ⟨j,r,f⟩ := find_index x2 b
  exact ⟨hp,i,l,j,r,e.1,e.2,f⟩

end SmallCover.Draft.Planar
