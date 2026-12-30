import SmallCover.Draft.SimpleSize

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

/-! The boundary is read on the integer grid, before division by the
common denominator. A cell includes its four edges. Its Boolean label
records membership of its open interior. -/

def filled (F : List Rect) (i j : ℤ) : Bool :=
  F.any fun e => decide (e.1.1 ≤ i ∧ i < e.2.1 ∧ e.1.2 ≤ j ∧ j < e.2.2)

theorem filled_iff : filled F i j = true ↔
    ∃ e ∈ F, e.1.1 ≤ i ∧ i < e.2.1 ∧ e.1.2 ≤ j ∧ j < e.2.2 := by
  simp [filled]

def band (i : ℤ) : Set ℝ := Icc (i:ℝ) (i+1)
def region (F : List Rect) := material (entries F)

theorem band_left (i : ℤ) : (i:ℝ) ∈ band i := ⟨le_rfl,by linarith⟩
theorem band_right (i : ℤ) : (i:ℝ) ∈ band (i-1) := by
  simp only [band,mem_Icc,Int.cast_sub,Int.cast_one]
  constructor <;> linarith

theorem incident {a b : ℤ} {x : ℝ} (ab : a < b) (h : x ∈ Icc (a:ℝ) b) :
    ∃ i : ℤ, x ∈ band i ∧ a ≤ i ∧ i < b := by
  by_cases e : x = b
  · exact ⟨b-1,e.symm ▸ band_right b,by omega,by omega⟩
  exact ⟨⌊x⌋,⟨Int.floor_le x,(Int.lt_floor_add_one x).le⟩,Int.le_floor.mpr h.1,
    Int.floor_lt.mpr (lt_of_le_of_ne h.2 e)⟩

theorem cell_in (h : filled F i j = true) : band i ×ˢ band j ⊆ region F := by
  obtain ⟨e,he,l,r,b,t⟩ := filled_iff.mp h
  intro p hp
  refine mem_iUnion₂.mpr ⟨e,he,⟨?_,?_⟩,?_,?_⟩
  · exact (Int.cast_le.mpr l).trans hp.1.1
  · exact hp.1.2.trans (by exact_mod_cast (show i+1 ≤ e.2.1 by omega))
  · exact (Int.cast_le.mpr b).trans hp.2.1
  · exact hp.2.2.trans (by exact_mod_cast (show j+1 ≤ e.2.2 by omega))

theorem closed_cells (pos : positive (entries F)) (h : p ∈ region F) :
    ∃ i j, p.1 ∈ band i ∧ p.2 ∈ band j ∧ filled F i j = true := by
  obtain ⟨e,he,g⟩ := mem_iUnion₂.mp h
  obtain ⟨i,x,l,r⟩ := incident (pos e he).1 g.1
  obtain ⟨j,y,b,t⟩ := incident (pos e he).2 g.2
  exact ⟨i,j,x,y,filled_iff.mpr ⟨e,he,l,r,b,t⟩⟩

theorem open_axis {l r : ℤ} {x : ℝ} (h : x ∈ Ioo (i:ℝ) (i+1)) (g : x ∈ Icc (l:ℝ) r) :
    l ≤ i ∧ i < r := by
  have a := g.1.trans_lt h.2
  have b := h.1.trans_le g.2
  have c : l < i+1 := by exact_mod_cast a
  exact ⟨by omega,Int.cast_lt.mp b⟩

theorem cell_out (h : filled F i j = false) :
    band i ×ˢ band j ⊆ closure (region F)ᶜ := by
  unfold band
  rw [← rectangle_closure (by linarith : (i:ℝ) < i+1) (by linarith : (j:ℝ) < j+1)]
  apply closure_mono
  intro p hp z
  obtain ⟨e,he,g⟩ := mem_iUnion₂.mp z
  have a := open_axis hp.1 g.1
  have b := open_axis hp.2 g.2
  exact Bool.noConfusion (h.symm.trans (filled_iff.mpr ⟨e,he,a.1,a.2,b⟩))

theorem near_axis (x : ℝ) : ∀ᶠ y in 𝓝 x, x ∈ band ⌊y⌋ := by
  have a : (⌈x⌉:ℝ) - 1 < x := by linarith [Int.ceil_lt_add_one x]
  filter_upwards [Ioo_mem_nhds a (Int.lt_floor_add_one x)] with y hy
  have b : ⌈x⌉-1 ≤ ⌊y⌋ := Int.le_floor.mpr (by push_cast; exact hy.1.le)
  have c : ⌊y⌋ < ⌊x⌋+1 := Int.floor_lt.mpr (by push_cast; exact hy.2)
  exact ⟨(Int.cast_le.mpr (show ⌊y⌋ ≤ ⌊x⌋ by omega)).trans (Int.floor_le _),
    (Int.le_ceil _).trans (by exact_mod_cast (show ⌈x⌉ ≤ ⌊y⌋+1 by omega))⟩

theorem transition (pos : positive (entries F)) :
    p ∈ frontier (region F) ↔
      ∃ i j a b, p.1 ∈ band i ∧ p.2 ∈ band j ∧ p.1 ∈ band a ∧ p.2 ∈ band b ∧
        filled F i j = true ∧ filled F a b = false := by
  constructor
  · intro h
    have cl : IsClosed (region F) := (compact_material (List.finite_toSet F)).isClosed
    obtain ⟨i,j,x,y,on⟩ := closed_cells pos (cl.closure_eq ▸ h.1)
    by_contra! bad
    apply h.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [(continuous_fst.tendsto p).eventually (near_axis p.1),
      (continuous_snd.tendsto p).eventually (near_axis p.2)] with q a b
    have t : filled F ⌊q.1⌋ ⌊q.2⌋ = true := by
      cases hh : filled F ⌊q.1⌋ ⌊q.2⌋
      · exact (bad i j _ _ x y a b on hh).elim
      · rfl
    exact cell_in t ⟨⟨Int.floor_le _,(Int.lt_floor_add_one _).le⟩,
      Int.floor_le _,(Int.lt_floor_add_one _).le⟩
  rintro ⟨i,j,a,b,x,y,u,v,t,f⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨subset_closure (cell_in t ⟨x,y⟩),cell_out f ⟨u,v⟩⟩

end SmallCover.Draft.Mesh.Rim
