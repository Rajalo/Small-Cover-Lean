import SmallCover.Draft.BarTree

/-! The new region is contained in the old one. Every right-half
sample remains, including on the top and bottom edges of the bars.
The resulting square-budget equivalence is simultaneous for all budgets. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {F : Set Bar} {D : Set Addr} {a b : Bar} {s : Addr} {p : Plane}

def region (F : Set Bar) (D : Set Addr) := unitImage 8 (material (layout F D))

theorem eighth {P : Set Plane} :
    p ∈ unitImage 8 P ↔ (8*p.1,8*p.2) ∈ P := by
  change (∃ q ∈ P, ((↑(8:ℤ):ℝ)⁻¹*q.1,(↑(8:ℤ):ℝ)⁻¹*q.2) = p) ↔ _
  constructor
  · rintro ⟨q,h,rfl⟩
    convert h using 1
    apply Prod.ext <;> norm_num <;> ring
  · intro h
    exact ⟨_,h,by apply Prod.ext <;> norm_num <;> ring⟩

theorem rib_in (x : (8*p.1,8*p.2) ∈ box (rib a)) : p ∈ full a := by
  simp only [box,rib,mem_prod,mem_Icc] at x
  push_cast at x
  rw [full,plate_mem]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem link_in (e : spans a b s) (x : (8*p.1,8*p.2) ∈ box (link s)) :
    p ∈ full a ∪ full b := by
  have place (a b : Bar) (g : spans a b s) (u : a.col + 1 = s.1 ∧ b.col = s.1) :
      p ∈ full a ∪ full b := by
    have l : (a.col:ℝ)+1 = s.1 := by exact_mod_cast u.1
    have r : (b.col:ℝ) = s.1 := by exact_mod_cast u.2
    have j := Int.cast_le (R:=ℝ) |>.mpr g.1.2.1
    have k := Int.cast_le (R:=ℝ) |>.mpr g.2.1.2.1
    have m : (s.2:ℝ)+1 ≤ a.top := by exact_mod_cast Int.add_one_le_of_lt g.1.2.2
    have n : (s.2:ℝ)+1 ≤ b.top := by exact_mod_cast Int.add_one_le_of_lt g.2.1.2.2
    simp only [box,link,mem_prod,mem_Icc] at x
    push_cast at x
    simp only [mem_union,full,plate_mem]
    rcases le_total p.1 (s.1:ℝ) with h|h
    · exact .inl ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    · exact .inr ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  rcases aligned e with t|t
  · exact place a b e t
  rw [union_comm]
  exact place b a e.flip t

theorem stays_in (g : Attached F D) : region F D ⊆ unionOf F := by
  intro z hz
  obtain ⟨e,h,w⟩ := mem_iUnion₂.mp (eighth.mp hz)
  rcases h with ⟨a,u,rfl⟩|⟨s,v,rfl⟩
  · exact mem_iUnion₂.mpr ⟨_,u,rib_in w⟩
  obtain ⟨a,x,b,y,t⟩ := g s v
  rcases link_in t w with left|right
  · exact mem_iUnion₂.mpr ⟨_,x,left⟩
  · exact mem_iUnion₂.mpr ⟨_,y,right⟩

theorem retain (g : a ∈ F) (y : ℝ) (h : y ∈ Icc (a.bot:ℝ) a.top)
    {t : ℝ} (l : 1/2 < t) (u : t < 1) : ((a.col:ℝ)+t,y) ∈ region F D := by
  apply eighth.mpr
  apply mem_iUnion₂.mpr
  refine ⟨rib a,.inl (mem_image_of_mem _ g),?_⟩
  simp only [box,rib,mem_prod,mem_Icc]
  push_cast
  exact ⟨⟨by linarith,by linarith⟩,by linarith [h.1],by linarith [h.2]⟩

theorem right_half (g : Attached F D) (i : ℤ) (y : ℝ) {u : ℝ}
    (small : 1/2 < u) (big : u < 1) :
    ((i:ℝ)+u,y) ∈ region F D ↔ ((i:ℝ)+u,y) ∈ unionOf F := by
  refine ⟨fun h => stays_in g h,?_⟩
  intro h
  obtain ⟨a,ha,w⟩ := mem_iUnion₂.mp h
  have x : (a.col:ℝ) ≤ i+u ∧ (i:ℝ)+u ≤ a.col + (1:ℝ) := w.1
  have l : a.col < i+1 := by exact_mod_cast (show (a.col:ℝ) < i + (1:ℝ) by linarith)
  have r : i < a.col+1 := by exact_mod_cast (show (i:ℝ) < a.col + (1:ℝ) by linarith)
  have e : i = a.col := by omega
  rw [e]
  exact retain ha y w.2 small big

theorem bar_preserves (g : Attached F D) : PreservesColumns (unionOf F) (region F D) := by
  refine ⟨stays_in g,?_⟩
  intro z hz
  obtain ⟨a,ha,w⟩ := mem_iUnion₂.mp hz
  exact subset_closure ⟨a.col,w.1.1,w.1.2,fun _ => retain ha z.2 w.2⟩

theorem bar_restore (g : Attached F D) (d : ℤ) (K : ℕ) :
    HasBoxes d (region F D) K ↔ HasBoxes d (unionOf F) K := restore (bar_preserves g) d K

end SmallCover.Draft.Mesh.Bars
