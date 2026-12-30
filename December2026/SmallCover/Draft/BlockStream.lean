import SmallCover.Draft.OuterProjection
import SmallCover.Draft.BlockSolution

/-! The occupied blocks are exactly the leaves of three successive open projections. A nonempty slab or column always has a nonempty child. Grid boundary contacts are discarded. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set
variable {M P : Set (Pt 3)} {b : ℕ} {u : Block}

def slice (M : Set (Pt 3)) (b : ℕ) (d : Fin 3) (z : ℤ) :=
  {x ∈ M | x d / (b:ℝ) ∈ Ioo (z:ℝ) (z+1)}
theorem slice_open (op : IsOpen M) (b : ℕ) (d : Fin 3) (z : ℤ) :
    IsOpen (slice M b d z) :=
  op.inter (isOpen_Ioo.preimage ((continuous_apply d).div_const _))

def leaf (M : Set (Pt 3)) (b : ℕ) (u : Block) :=
  slice (slice (slice M b 0 (u 0)) b 1 (u 1)) b 2 (u 2)
theorem leaf_iff {x : Pt 3} :
    x ∈ leaf M b u ↔ x ∈ M ∧ ∀ i, x i/(b:ℝ) ∈ Ioo (u i:ℝ) (u i+1) := by
  constructor
  · rintro ⟨⟨⟨h,g⟩,f⟩,e⟩
    exact ⟨h,fun i => by fin_cases i <;> assumption⟩
  rintro ⟨h,g⟩
  exact ⟨⟨⟨h,g 0⟩,g 1⟩,g 2⟩

theorem owner_coords (hb : 0 < b) {x : Pt 3} (g : x ∈ off 3) (j : Fin 3) :
    let k := owner b (low x) j
    x j/(b:ℝ) ∈ Ioo (k:ℝ) (k+1) := by
  intro k
  have b' : (0:ℝ) < b := by exact_mod_cast hb
  obtain ⟨l,h⟩ := owner_range (m:=(b:ℤ)) (by exact_mod_cast hb) ⌊x j⌋
  have a : (k:ℝ)*b ≤ (⌊x j⌋:ℝ) := by
    change (k:ℝ)*(b:ℝ) ≤ _
    exact_mod_cast (show k*(b:ℤ) ≤ _ from l)
  have e : (⌊x j⌋:ℝ)+1 ≤ ((k:ℝ)+1)*b := by
    exact_mod_cast (show ⌊x j⌋+1 ≤ (k+1)*(b:ℤ) from h)
  exact ⟨(lt_div_iff₀ b').mpr (a.trans_lt (g _)),
    (div_lt_iff₀ b').mpr ((Int.lt_floor_add_one _).trans_le e)⟩

theorem slice_child (hb : 0 < b) (op : IsOpen M) (d : Fin 3) :
    M.Nonempty ↔ ∃ z, (slice M b d z).Nonempty := by
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨p,hp,g⟩ := mem_closure_iff.mp (dense_off x) M op hx
    exact ⟨_,p,hp,owner_coords hb g d⟩
  rintro ⟨_,x,hx,_⟩
  exact ⟨x,hx⟩

theorem unique_band {i j : ℤ} {t : ℝ} (a : t ∈ Ioo (i:ℝ) (i+1))
    (b : t ∈ Ioo (j:ℝ) (j+1)) : i = j := by
  have l : (i:ℝ) < j+1 := a.1.trans b.2
  have h : (j:ℝ) < i+1 := b.1.trans a.2
  have l' : i < j+1 := by exact_mod_cast l
  have h' : j < i+1 := by exact_mod_cast h
  omega

theorem Atoms.stream_exact {I : Type} [Fintype I] {k : I → Index 3}
    {A : I → Set (Pt 3)} (H : Atoms (interior P) k A) (hb : 0 < b) :
    u ∈ activeBlocks b k ↔ (leaf (interior P) b u).Nonempty := by
  constructor
  · intro hu
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨p,hp⟩ := (H.conn3 i).nonempty
    obtain ⟨ip,v⟩ := H.inside i hp
    obtain ⟨e,g⟩ := voxel_floor v
    refine ⟨p,leaf_iff.mpr ⟨ip,?_⟩⟩
    rw [← e]
    exact owner_coords hb g
  rintro ⟨x,hx⟩
  have op : IsOpen (leaf (interior P) b u) :=
    slice_open (slice_open (slice_open isOpen_interior _ _ _) _ _ _) _ _ _
  obtain ⟨p,hp,g⟩ := mem_closure_iff.mp (dense_off x) _ op hx
  obtain ⟨ip,a⟩ := leaf_iff.mp hp
  obtain ⟨i,hi⟩ := mem_iUnion.mp (H.cover ⟨ip,g⟩)
  have e := (voxel_floor (H.inside i hi).2).1
  refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,?_⟩
  change owner b (k i) = u
  rw [← e]
  exact funext fun j => unique_band (owner_coords hb g j) (a j)

end SmallCover.Draft.Grid
