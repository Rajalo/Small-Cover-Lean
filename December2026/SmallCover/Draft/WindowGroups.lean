import SmallCover.Draft.WindowCandidates
import SmallCover.Draft.Atoms
import SmallCover.Draft.Fast

/-! Lemma 18. Enumerating all complete windows by copies of voxel records. Empty voxels participate in the same count as nonempty voxels. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Finset
variable {d : ℕ} {k a : Index d} {b : ℕ}
abbrev Digits (d b : ℕ) := Fin d → Fin (b+1)
def sendTo (b : ℕ) (k : Index d) (j : Digits d b) : Index d := fun i => k i-(j i).val
def startsAt (b : ℕ) (k : Index d) := univ.image (sendTo b k)
def locations (b : ℕ) (a : Index d) : Finset (Index d) :=
  univ.image (fun j : Digits d b => fun i => a i+(j i).val)
def insideGrid (b : ℕ) (a k : Index d) := ∀ i, a i ≤ k i ∧ k i ≤ a i + (b:ℤ)

theorem locations_count (b : ℕ) (a : Index d) : (locations b a).card = (b+1)^d := by
  have h : Function.Injective (fun j : Digits d b => fun i => a i+(j i).val) := by
    intro x y e
    funext i
    have g := congrFun e i
    simp at g
    exact Fin.ext (by omega)
  rw [locations,card_image_of_injective _ h,card_univ]
  simp [Digits,Fintype.card_fun]

theorem inside_iff : k ∈ locations b a ↔ insideGrid b a k := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    intro i
    dsimp only
    have := (j i).isLt
    omega
  · intro h
    let j (i : Fin d) : Fin (b+1) := ⟨(k i-a i).toNat,by have := h i; omega⟩
    exact mem_image.mpr ⟨j,mem_univ _,funext fun i => by dsimp [j]; have := h i; omega⟩

theorem send_iff : a ∈ startsAt b k ↔ k ∈ locations b a := by
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j,mem_univ _,funext fun i => by simp [sendTo]⟩
  · intro h
    obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨j,mem_univ _,funext fun i => by simp [sendTo]⟩

theorem copied_atom : a ∈ startsAt b k ↔ win 0 k ⊆ win b a := by
  rw [send_iff,inside_iff]
  constructor
  · intro h x hx i
    have g : (a i:ℝ) ≤ k i ∧ (k i:ℝ) ≤ a i + (b:ℝ) := by exact_mod_cast h i
    have q := hx i
    simp only [Nat.cast_zero] at q
    constructor <;> linarith
  · exact fun h i => by exact_mod_cast voxel_limits h i

def groups (L : Finset (Index d)) (b : ℕ) :=
  (L.biUnion (startsAt b)).filter (fun a => (L.filter fun k => a ∈ startsAt b k).card = (b+1)^d)

theorem group_iff (L : Finset (Index d)) :
    a ∈ groups L b ↔ locations b a ⊆ L := by
  have eq : L.filter (fun k => a ∈ startsAt b k) = locations b a ∩ L := by
    ext k
    simp [send_iff,and_comm]
  rw [groups,mem_filter,eq,← locations_count b a]
  constructor
  · rintro ⟨_,h⟩
    have same := eq_of_subset_of_card_le inter_subset_left h.ge
    exact inter_eq_left.mp same
  · intro s
    have ha : a ∈ locations b a := inside_iff.mpr (by intro; omega)
    exact ⟨mem_biUnion.mpr ⟨a,s ha,send_iff.mpr ha⟩,by rw [inter_eq_left.mpr s]⟩

def closedWindow (b : ℕ) (a : Index d) := box (fun j => (a j:ℝ)) ((b:ℝ)+1)
theorem window_covered (L : Finset (Index d)) :
    a ∈ groups L b ↔ closedWindow b a ⊆ ⋃ k ∈ L, closedWindow 0 k := by
  rw [group_iff]
  constructor
  · intro s x hx
    let k : Index d := fun i => min ⌊x i⌋ (a i + b)
    have h (i : Fin d) : a i ≤ k i ∧ k i ≤ a i + (b:ℤ) := by
      have l := Int.le_floor.mpr (hx i).1
      dsimp [k]; omega
    refine Set.mem_iUnion₂.mpr ⟨k,s (inside_iff.mpr h),?_⟩
    intro i
    simp only [k,Nat.cast_zero,zero_add]
    constructor
    · exact Int.le_floor.mp (min_le_left _ _)
    · by_cases e : ⌊x i⌋ ≤ a i + (b:ℤ)
      · rw [min_eq_left e]; exact (Int.lt_floor_add_one (x i)).le
      rw [min_eq_right (le_of_not_ge e)]
      push_cast
      linarith [(hx i).2]
  · intro s k hk
    let x : Pt d := fun i => k i + (1:ℝ)/2
    have hx : x ∈ closedWindow b a := by
      intro i
      have g : (a i:ℝ) ≤ k i ∧ (k i:ℝ) ≤ a i + (b:ℝ) := by exact_mod_cast inside_iff.mp hk i
      dsimp [x]; constructor <;> linarith
    obtain ⟨u,hu,g⟩ := Set.mem_iUnion₂.mp (s hx)
    have eq : k = u := by
      funext i
      have h := g i
      simp only [x,Nat.cast_zero] at h
      have l : u i < k i + 1 := by exact_mod_cast (show (u i:ℝ) < k i + 1 by linarith)
      have r : k i < u i + 1 := by exact_mod_cast (show (k i:ℝ) < u i + 1 by linarith)
      omega
    exact eq.symm ▸ hu

end SmallCover.Draft.Grid
