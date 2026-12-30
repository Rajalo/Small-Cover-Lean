import SmallCover.Draft.BarDecomposition
import SmallCover.Draft.Junction

/-! Coordinates in eighths of the original grid spacing. Each bar keeps
the right half of its column. A link straddles a column boundary and
enters the two selected bars by one eighth. Distinct links never touch. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


def rib (a : Bar) : Rect := ((8*a.col+4,8*a.bot),(8*a.col+8,8*a.top))
def link (s : Addr) : Rect := ((8*s.1-1,8*s.2+2),(8*s.1+5,8*s.2+6))

def socket (a : Bar) (s : Addr) :=
  (a.col + 1 = s.1 ∨ a.col = s.1) ∧ a.bot ≤ s.2 ∧ s.2 < a.top

def spans (a b : Bar) (s : Addr) := socket a s ∧ socket b s ∧ a.col ≠ b.col
def layout (F : Set Bar) (D : Set Addr) := rib '' F ∪ link '' D

variable {F : Set Bar} {a b u : Bar} {s t : Addr} {D : Set Addr} {R Q : Rect}

theorem spans.flip (h : spans a b s) : spans b a s := ⟨h.2.1,h.1,h.2.2.symm⟩

theorem aligned (h : spans a b s) :
    (a.col+1 = s.1 ∧ b.col = s.1) ∨ (b.col+1 = s.1 ∧ a.col = s.1) := by
  unfold spans socket at h; omega

theorem contact_bounds {p : Plane} (x : p ∈ box R) (y : p ∈ box Q) :
    R.1.1 ≤ Q.2.1 ∧ Q.1.1 ≤ R.2.1 ∧ R.1.2 ≤ Q.2.2 ∧ Q.1.2 ≤ R.2.2 :=
  ⟨Int.cast_le.mp (x.1.1.trans y.1.2),Int.cast_le.mp (y.1.1.trans x.1.2),
   Int.cast_le.mp (x.2.1.trans y.2.2),Int.cast_le.mp (y.2.1.trans x.2.2)⟩

theorem rib_separate (h : Split F) (u : a ∈ F) (v : b ∈ F) (ne : a ≠ b) :
    Disjoint (box (rib a)) (box (rib b)) := by
  apply disjoint_left.mpr
  intro p x y
  have g := contact_bounds x y
  simp only [rib] at g
  exact ne (h.gap _ u _ v (by omega) (by unfold overlap; omega))

theorem link_separate (ne : s ≠ t) : Disjoint (box (link s)) (box (link t)) := by
  apply disjoint_left.mpr
  intro p x y
  have g := contact_bounds x y
  simp only [link] at g
  exact ne (Prod.ext (by omega) (by omega))

theorem contact_socket {p : Plane} (x : p ∈ box (rib a)) (y : p ∈ box (link s)) :
    socket a s := by
  have g := contact_bounds x y
  simp only [rib,link] at g
  unfold socket
  omega

theorem only_pair (h : Split F) (i : a ∈ F) (j : b ∈ F) (k : u ∈ F) (e : spans a b s)
    (g : socket u s) : u = a ∨ u = b := by
  have d := aligned e
  unfold spans socket at e
  unfold socket at g
  by_cases l : u.col = a.col
  · exact .inl (h.gap _ k _ i l (by unfold overlap; omega))
  exact .inr (h.gap _ k _ j (by omega) (by unfold overlap; omega))

theorem link_junction (e : spans a b s) : Junction (box (rib a)) (box (rib b)) (box (link s)) := by
  have order (a b : Bar) (z : spans a b s) (p : a.col+1 = s.1 ∧ b.col = s.1) :
      Junction (box (rib a)) (box (rib b)) (box (link s)) := by
    unfold spans socket at z
    simp only [box,rib,link]
    apply bridge_shape <;> exact_mod_cast (by omega)
  rcases aligned e with g|g
  · exact order a b e g
  exact (order b a e.flip g).flip

theorem layout_valid (h : Valid F) (fin : D.Finite) :
    (layout F D).Finite ∧ positive (layout F D) ∧ noOpposite (layout F D) := by
  refine ⟨(h.fin.image _).union (fin.image _),?_,?_⟩
  · rintro e (⟨a,x,rfl⟩|⟨s,_,rfl⟩)
    · have := h.pos _ x; simp only [rib]; omega
    · simp only [link]; omega
  · rintro e (⟨a,x,rfl⟩|⟨s,_,rfl⟩) f (⟨b,y,rfl⟩|⟨t,_,rfl⟩)
    · have := h.sep _ x _ y; simp only [rib]; omega
    all_goals simp only [rib,link]; omega

end SmallCover.Draft.Mesh.Bars
