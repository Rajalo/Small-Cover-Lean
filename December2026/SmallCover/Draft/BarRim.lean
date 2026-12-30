import SmallCover.Draft.Replug
import SmallCover.Draft.LocalBoxes

/-! Rectangular boundary arcs. Removing an open interval from one
vertical side leaves a connected set containing both endpoints. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


def plate (l r b t : ℝ) := (Icc l r ×ˢ Icc b t : Set Plane)
def vert (x b t : ℝ) := ({x} ×ˢ Icc b t : Set Plane)
def horiz (l r y : ℝ) := (Icc l r ×ˢ {y} : Set Plane)
variable {l r b t u v c d w z : ℝ} {p : Plane}

theorem plate_mem : p ∈ plate l r b t ↔ (l ≤ p.1 ∧ p.1 ≤ r) ∧ b ≤ p.2 ∧ p.2 ≤ t := Iff.rfl

theorem plate_open : p ∈ interior (plate l r b t) ↔ (l < p.1 ∧ p.1 < r) ∧ b < p.2 ∧ p.2 < t := by
  simp only [plate,interior_prod_eq,interior_Icc,mem_prod,mem_Ioo]

theorem plate_closed : IsClosed (plate l r b t) := isClosed_Icc.prod isClosed_Icc

theorem on_rim : p ∈ frontier (plate l r b t) ↔
    (l ≤ p.1 ∧ p.1 ≤ r) ∧ (b ≤ p.2 ∧ p.2 ≤ t) ∧
    (p.1 = l ∨ p.1 = r ∨ p.2 = b ∨ p.2 = t) := by
  rw [frontier,plate_closed.closure_eq,mem_diff,plate_open,plate_mem]
  constructor
  · rintro ⟨⟨x,y⟩,g⟩
    refine ⟨x,y,?_⟩
    by_contra! a
    exact g ⟨⟨lt_of_le_of_ne x.1 (Ne.symm a.1),lt_of_le_of_ne x.2 a.2.1⟩,
      lt_of_le_of_ne y.1 (Ne.symm a.2.2.1),lt_of_le_of_ne y.2 a.2.2.2⟩
  · rintro ⟨x,y,a⟩
    refine ⟨⟨x,y⟩,?_⟩
    rintro ⟨⟨j,k⟩,h,g⟩
    rcases a with a|a|a|a <;> linarith

theorem vert_conn (w : ℝ) (h : b ≤ t) : IsConnected (vert w b t) :=
  isConnected_singleton.prod (isConnected_Icc h)

theorem horiz_conn (h : l ≤ r) (y : ℝ) : IsConnected (horiz l r y) :=
  (isConnected_Icc h).prod isConnected_singleton

def arc (l r b t w z c d : ℝ) :=
  (((vert z b t ∪ horiz l r b) ∪ horiz l r t) ∪ vert w b c) ∪ vert w d t

theorem arc_conn (b₁ : b ≤ c) (b₂ : d ≤ t) (bt : b ≤ t)
    (hw : w ∈ Icc l r) (hz : z ∈ Icc l r) : IsConnected (arc l r b t w z c d) := by
  have h := hw.1.trans hw.2
  have bot := IsConnected.union (s:=vert z b t) (t:=horiz l r b)
    ⟨(z,b),⟨rfl,le_rfl,bt⟩,hz,rfl⟩ (vert_conn z bt) (horiz_conn h b)
  have top := IsConnected.union (t:=horiz l r t)
    ⟨(z,t),.inl ⟨rfl,bt,le_rfl⟩,hz,rfl⟩ bot (horiz_conn h t)
  have a := IsConnected.union (t:=vert w b c)
    ⟨(w,b),.inl (.inr ⟨hw,rfl⟩),rfl,le_rfl,b₁⟩ top (vert_conn w b₁)
  exact IsConnected.union ⟨(w,t),.inl (.inr ⟨hw,rfl⟩),rfl,b₂,le_rfl⟩ a (vert_conn w b₂)

theorem complete_rim (x : l ≤ r) (y : b ≤ t) : IsConnected (frontier (plate l r b t)) := by
  have eq : frontier (plate l r b t) = arc l r b t l r b b := by
    ext p
    rw [on_rim]
    constructor
    · rintro ⟨h,g,k|k|k|k⟩
      · exact .inr ⟨k,g⟩
      · exact .inl (.inl (.inl (.inl ⟨k,g⟩)))
      · exact .inl (.inl (.inl (.inr ⟨h,k⟩)))
      · exact .inl (.inl (.inr ⟨h,k⟩))
    simp only [arc,horiz,vert,mem_union,mem_prod,mem_Icc,mem_singleton_iff]
    rintro ((((⟨e,g⟩|⟨h,e⟩)|⟨h,e⟩)|⟨e,g⟩)|⟨e,g⟩)
    · exact ⟨by rw [e]; exact ⟨x,le_rfl⟩,g,.inr (.inl e)⟩
    · exact ⟨h,by rw [e]; exact ⟨le_rfl,y⟩,.inr (.inr (.inl e))⟩
    · exact ⟨h,by rw [e]; exact ⟨y,le_rfl⟩,.inr (.inr (.inr e))⟩
    · exact ⟨by rw [e]; exact ⟨le_rfl,x⟩,⟨g.1,g.2.trans y⟩,.inl e⟩
    · exact ⟨by rw [e]; exact ⟨le_rfl,x⟩,g,.inl e⟩
  rw [eq]
  exact arc_conn le_rfl y y ⟨le_rfl,x⟩ ⟨x,le_rfl⟩

end SmallCover.Draft.Mesh.Bars
