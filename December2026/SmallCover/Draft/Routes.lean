import SmallCover.Draft.Loops
/-! The four concrete routes of the crossing gadget. The coordinate origin
(a,b) is arbitrary. Occupancy and the missing positions are checked as
finite sets. No arithmetic restrictions are placed on external blocks. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
set_option maxHeartbeats 1200000
variable {m a b p q : ℤ} {B : Finset Addr} {x y : Signal}
def pattern : Finset Addr := {(0,7),(0,8),(0,9),(1,5),(1,6),(1,7),(1,9),(2,4),(2,9),(3,4),(3,9),(4,2),(4,3),(4,4),(4,9),(5,1),(5,3),(5,4),(5,5),(5,9),(6,1),(6,3),(6,6),(6,9),(7,0),(7,1),(7,4),(7,5),(7,6),(7,7),(7,8),(8,0),(8,6),(9,0),(9,1),(9,2),(9,3),(9,4),(9,5)}
def forbidden : Finset Addr := {(-1,7),(-1,9),(1,4),(1,8),(2,5),(4,1),(5,2),(5,6),(6,4),(6,5),(6,8),(7,-1),(7,3),(7,9),(8,1),(8,5),(9,-1),(9,6)}

structure Patch (B : Finset Addr) (a b : ℤ) : Prop where
  on : ∀ i j, (i,j) ∈ pattern → (a+i,b+j) ∈ B
  off : ∀ i j, (i,j) ∈ forbidden → (a+i,b+j) ∉ B

def xLocal (m p q i j : ℤ) :=
  if j = 0 then p else
  if (i,j) ∈ ({(0,8)} : Finset Addr) then m else
  if (i,j) ∈ ({(1,5),(2,4),(3,4),(4,4)} : Finset Addr) then (-q) else
  if (i,j) ∈ ({(1,9),(2,9),(3,9),(4,9),(5,9),(6,9),(7,8)} : Finset Addr) then (q-1) else
  if (i,j) ∈ ({(4,2),(5,1),(6,1),(7,1),(9,1)} : Finset Addr) then p else
  if (i,j) ∈ ({(5,3),(6,3),(7,4)} : Finset Addr) then (1-q) else
  if (i,j) ∈ ({(5,4)} : Finset Addr) then (-m) else
  if (i,j) ∈ ({(5,5),(6,6),(7,6),(8,6),(9,5)} : Finset Addr) then (1-p) else
  0

def yLocal (m p q i j : ℤ) :=
  if i = 0 then q else
  if (i,j) ∈ ({(1,5),(1,6),(1,7),(1,9),(2,4)} : Finset Addr) then q else
  if (i,j) ∈ ({(4,2),(4,3),(5,1)} : Finset Addr) then (-p) else
  if (i,j) ∈ ({(4,4)} : Finset Addr) then (-m) else
  if (i,j) ∈ ({(5,4),(5,5),(6,6)} : Finset Addr) then (1-p) else
  if (i,j) ∈ ({(6,3),(6,9),(7,4),(7,5),(7,6),(7,7),(7,8)} : Finset Addr) then (1-q) else
  if (i,j) ∈ ({(8,0)} : Finset Addr) then m else
  if (i,j) ∈ ({(8,6),(9,1),(9,2),(9,3),(9,4),(9,5)} : Finset Addr) then (p-1) else
  0

def tinted (x y : Signal) (a b m p q : ℤ) :=
  ∀ i j, (i,j) ∈ pattern → x (a+i,b+j) = xLocal m p q i j ∧ y (a+i,b+j) = yLocal m p q i j

theorem tint_bounds (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (i j : ℤ) :
    (-m ≤ xLocal m p q i j ∧ xLocal m p q i j ≤ m) ∧
    (-m ≤ yLocal m p q i j ∧ yLocal m p q i j ≤ m) := by
  constructor
  · unfold xLocal; split_ifs <;> omega
  · unfold yLocal; split_ifs <;> omega

def routes (m a b : ℤ) : Set Addr :=
  hRun m (b+1) (a+5) (a+7) ∪
  down m (a+5) (b+2) ∪
  vRun m (a+4) (b+2) (b+3) ∪
  vRun m (a+1) (b+5) (b+7) ∪
  down m (a+2) (b+5) ∪
  hRun m (b+4) (a+2) (a+4) ∪
  vRun m (a+9) (b+1) (b+5) ∪
  down m (a+9) (b+6) ∪
  hRun m (b+6) (a+6) (a+8) ∪
  up m (a+6) (b+6) ∪
  vRun m (a+5) (b+4) (b+5) ∪
  hRun m (b+9) (a+1) (a+6) ∪
  down m (a+7) (b+9) ∪
  vRun m (a+7) (b+4) (b+8) ∪
  up m (a+7) (b+4) ∪
  hRun m (b+3) (a+5) (a+6)

theorem Patch.slot0 (s : Patch B a b) : H B (b+1) (a+5) (a+7) := by
  intro w hl hr
  rcases (show w = (a+5) ∨ w = (a+6) ∨ w = (a+7) by omega) with h|h|h <;> subst w
  · exact s.on 5 1 (by decide)
  · exact s.on 6 1 (by decide)
  · exact s.on 7 1 (by decide)
theorem Patch.slot1 (s : Patch B a b) : Down B (a+5) (b+2) := by
  simp only [Down,vacantDown, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 4 2 (by decide),s.on 5 1 (by decide),s.off 4 1 (by decide),s.off 5 2 (by decide)⟩
theorem Patch.slot2 (s : Patch B a b) : V B (a+4) (b+2) (b+3) := by
  intro w hl hr
  rcases (show w = (b+2) ∨ w = (b+3) by omega) with h|h <;> subst w
  · exact s.on 4 2 (by decide)
  · exact s.on 4 3 (by decide)
theorem Patch.slot3 (s : Patch B a b) : V B (a+1) (b+5) (b+7) := by
  intro w hl hr
  rcases (show w = (b+5) ∨ w = (b+6) ∨ w = (b+7) by omega) with h|h|h <;> subst w
  · exact s.on 1 5 (by decide)
  · exact s.on 1 6 (by decide)
  · exact s.on 1 7 (by decide)
theorem Patch.slot4 (s : Patch B a b) : Down B (a+2) (b+5) := by
  simp only [Down,vacantDown, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 1 5 (by decide),s.on 2 4 (by decide),s.off 1 4 (by decide),s.off 2 5 (by decide)⟩
theorem Patch.slot5 (s : Patch B a b) : H B (b+4) (a+2) (a+4) := by
  intro w hl hr
  rcases (show w = (a+2) ∨ w = (a+3) ∨ w = (a+4) by omega) with h|h|h <;> subst w
  · exact s.on 2 4 (by decide)
  · exact s.on 3 4 (by decide)
  · exact s.on 4 4 (by decide)
theorem Patch.slot6 (s : Patch B a b) : V B (a+9) (b+1) (b+5) := by
  intro w hl hr
  rcases (show w = (b+1) ∨ w = (b+2) ∨ w = (b+3) ∨ w = (b+4) ∨ w = (b+5) by omega) with h|h|h|h|h <;> subst w
  · exact s.on 9 1 (by decide)
  · exact s.on 9 2 (by decide)
  · exact s.on 9 3 (by decide)
  · exact s.on 9 4 (by decide)
  · exact s.on 9 5 (by decide)
theorem Patch.slot7 (s : Patch B a b) : Down B (a+9) (b+6) := by
  simp only [Down,vacantDown, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 8 6 (by decide),s.on 9 5 (by decide),s.off 8 5 (by decide),s.off 9 6 (by decide)⟩
theorem Patch.slot8 (s : Patch B a b) : H B (b+6) (a+6) (a+8) := by
  intro w hl hr
  rcases (show w = (a+6) ∨ w = (a+7) ∨ w = (a+8) by omega) with h|h|h <;> subst w
  · exact s.on 6 6 (by decide)
  · exact s.on 7 6 (by decide)
  · exact s.on 8 6 (by decide)
theorem Patch.slot9 (s : Patch B a b) : Up B (a+6) (b+6) := by
  simp only [Up,vacantUp, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 5 5 (by decide),s.on 6 6 (by decide),s.off 5 6 (by decide),s.off 6 5 (by decide)⟩
theorem Patch.slot10 (s : Patch B a b) : V B (a+5) (b+4) (b+5) := by
  intro w hl hr
  rcases (show w = (b+4) ∨ w = (b+5) by omega) with h|h <;> subst w
  · exact s.on 5 4 (by decide)
  · exact s.on 5 5 (by decide)
theorem Patch.slot11 (s : Patch B a b) : H B (b+9) (a+1) (a+6) := by
  intro w hl hr
  rcases (show w = (a+1) ∨ w = (a+2) ∨ w = (a+3) ∨ w = (a+4) ∨ w = (a+5) ∨ w = (a+6) by omega) with h|h|h|h|h|h <;> subst w
  · exact s.on 1 9 (by decide)
  · exact s.on 2 9 (by decide)
  · exact s.on 3 9 (by decide)
  · exact s.on 4 9 (by decide)
  · exact s.on 5 9 (by decide)
  · exact s.on 6 9 (by decide)
theorem Patch.slot12 (s : Patch B a b) : Down B (a+7) (b+9) := by
  simp only [Down,vacantDown, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 6 9 (by decide),s.on 7 8 (by decide),s.off 6 8 (by decide),s.off 7 9 (by decide)⟩
theorem Patch.slot13 (s : Patch B a b) : V B (a+7) (b+4) (b+8) := by
  intro w hl hr
  rcases (show w = (b+4) ∨ w = (b+5) ∨ w = (b+6) ∨ w = (b+7) ∨ w = (b+8) by omega) with h|h|h|h|h <;> subst w
  · exact s.on 7 4 (by decide)
  · exact s.on 7 5 (by decide)
  · exact s.on 7 6 (by decide)
  · exact s.on 7 7 (by decide)
  · exact s.on 7 8 (by decide)
theorem Patch.slot14 (s : Patch B a b) : Up B (a+7) (b+4) := by
  simp only [Up,vacantUp, add_sub_assoc, show (5:ℤ)-1 = 4 by decide, show (2:ℤ)-1 = 1 by decide, show (6:ℤ)-1 = 5 by decide, show (9:ℤ)-1 = 8 by decide, show (7:ℤ)-1 = 6 by decide, show (4:ℤ)-1 = 3 by decide]
  exact ⟨s.on 6 3 (by decide),s.on 7 4 (by decide),s.off 6 4 (by decide),s.off 7 3 (by decide)⟩
theorem Patch.slot15 (s : Patch B a b) : H B (b+3) (a+5) (a+6) := by
  intro w hl hr
  rcases (show w = (a+5) ∨ w = (a+6) by omega) with h|h <;> subst w
  · exact s.on 5 3 (by decide)
  · exact s.on 6 3 (by decide)

theorem routed_offsets (hm : 4 ≤ m) (h : bounded m B x y) (s : Patch B a b)
    (cov : Served m B x y (routes m a b)) :
    y (a+4,b+3) ≤ -x (a+7,b+1) ∧ x (a+4,b+4) ≤ -y (a+1,b+7) ∧
    -y (a+5,b+4) ≤ y (a+9,b+1) ∧ -x (a+5,b+3) ≤ x (a+1,b+9) := by
  simp only [routes,union_iff] at cov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0,c1⟩,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩,c12⟩,c13⟩,c14⟩,c15⟩ := cov
  have h0 := (horizontal hm h (s.slot0)).mp c0 _ _ le_rfl (by omega) le_rfl
  have h1 := (fall_iff hm h (s.slot1)).mp c1
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h1
  have h2 := (vertical hm h (s.slot2)).mp c2 _ _ le_rfl (by omega) le_rfl
  have h3 := (vertical hm h (s.slot3)).mp c3 _ _ le_rfl (by omega) le_rfl
  have h4 := (fall_iff hm h (s.slot4)).mp c4
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h4
  have h5 := (horizontal hm h (s.slot5)).mp c5 _ _ le_rfl (by omega) le_rfl
  have h6 := (vertical hm h (s.slot6)).mp c6 _ _ le_rfl (by omega) le_rfl
  have h7 := (fall_iff hm h (s.slot7)).mp c7
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h7
  have h8 := (horizontal hm h (s.slot8)).mp c8 _ _ le_rfl (by omega) le_rfl
  have h9 := (rise_iff hm h (s.slot9)).mp c9
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h9
  have h10 := (vertical hm h (s.slot10)).mp c10 _ _ le_rfl (by omega) le_rfl
  have h11 := (horizontal hm h (s.slot11)).mp c11 _ _ le_rfl (by omega) le_rfl
  have h12 := (fall_iff hm h (s.slot12)).mp c12
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h12
  have h13 := (vertical hm h (s.slot13)).mp c13 _ _ le_rfl (by omega) le_rfl
  have h14 := (rise_iff hm h (s.slot14)).mp c14
  simp only [max_le_iff,le_min_iff, add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide] at h14
  have h15 := (horizontal hm h (s.slot15)).mp c15 _ _ le_rfl (by omega) le_rfl
  omega


theorem routes_complete (hm : 4 ≤ m) (h : bounded m B x y) (s : Patch B a b)
    (f : tinted x y a b m p q) : Served m B x y (routes m a b) := by
  simp only [routes,union_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · apply (horizontal hm h (s.slot0)).mpr
    have eq (w : ℤ) (hl : (a+5) ≤ w) (hr : w ≤ (a+7)) : x (w,b+1) = p := by
      rcases (show w = (a+5) ∨ w = (a+6) ∨ w = (a+7) by omega) with hw|hw|hw <;> subst w
      · exact (f 5 1 (by decide)).1
      · exact (f 6 1 (by decide)).1
      · exact (f 7 1 (by decide)).1
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (fall_iff hm h (s.slot1)).mpr
    have x42 : x ((a+4),(b+2)) = p := (f 4 2 (by decide)).1
    have y42 : y ((a+4),(b+2)) = (-p) := (f 4 2 (by decide)).2
    have x51 : x ((a+5),(b+1)) = p := (f 5 1 (by decide)).1
    have y51 : y ((a+5),(b+1)) = (-p) := (f 5 1 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (vertical hm h (s.slot2)).mpr
    have eq (w : ℤ) (hl : (b+2) ≤ w) (hr : w ≤ (b+3)) : y (a+4,w) = (-p) := by
      rcases (show w = (b+2) ∨ w = (b+3) by omega) with hw|hw <;> subst w
      · exact (f 4 2 (by decide)).2
      · exact (f 4 3 (by decide)).2
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (vertical hm h (s.slot3)).mpr
    have eq (w : ℤ) (hl : (b+5) ≤ w) (hr : w ≤ (b+7)) : y (a+1,w) = q := by
      rcases (show w = (b+5) ∨ w = (b+6) ∨ w = (b+7) by omega) with hw|hw|hw <;> subst w
      · exact (f 1 5 (by decide)).2
      · exact (f 1 6 (by decide)).2
      · exact (f 1 7 (by decide)).2
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (fall_iff hm h (s.slot4)).mpr
    have x15 : x ((a+1),(b+5)) = (-q) := (f 1 5 (by decide)).1
    have y15 : y ((a+1),(b+5)) = q := (f 1 5 (by decide)).2
    have x24 : x ((a+2),(b+4)) = (-q) := (f 2 4 (by decide)).1
    have y24 : y ((a+2),(b+4)) = q := (f 2 4 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (horizontal hm h (s.slot5)).mpr
    have eq (w : ℤ) (hl : (a+2) ≤ w) (hr : w ≤ (a+4)) : x (w,b+4) = (-q) := by
      rcases (show w = (a+2) ∨ w = (a+3) ∨ w = (a+4) by omega) with hw|hw|hw <;> subst w
      · exact (f 2 4 (by decide)).1
      · exact (f 3 4 (by decide)).1
      · exact (f 4 4 (by decide)).1
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (vertical hm h (s.slot6)).mpr
    have eq (w : ℤ) (hl : (b+1) ≤ w) (hr : w ≤ (b+5)) : y (a+9,w) = (p-1) := by
      rcases (show w = (b+1) ∨ w = (b+2) ∨ w = (b+3) ∨ w = (b+4) ∨ w = (b+5) by omega) with hw|hw|hw|hw|hw <;> subst w
      · exact (f 9 1 (by decide)).2
      · exact (f 9 2 (by decide)).2
      · exact (f 9 3 (by decide)).2
      · exact (f 9 4 (by decide)).2
      · exact (f 9 5 (by decide)).2
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (fall_iff hm h (s.slot7)).mpr
    have x86 : x ((a+8),(b+6)) = (1-p) := (f 8 6 (by decide)).1
    have y86 : y ((a+8),(b+6)) = (p-1) := (f 8 6 (by decide)).2
    have x95 : x ((a+9),(b+5)) = (1-p) := (f 9 5 (by decide)).1
    have y95 : y ((a+9),(b+5)) = (p-1) := (f 9 5 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (horizontal hm h (s.slot8)).mpr
    have eq (w : ℤ) (hl : (a+6) ≤ w) (hr : w ≤ (a+8)) : x (w,b+6) = (1-p) := by
      rcases (show w = (a+6) ∨ w = (a+7) ∨ w = (a+8) by omega) with hw|hw|hw <;> subst w
      · exact (f 6 6 (by decide)).1
      · exact (f 7 6 (by decide)).1
      · exact (f 8 6 (by decide)).1
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (rise_iff hm h (s.slot9)).mpr
    have x55 : x ((a+5),(b+5)) = (1-p) := (f 5 5 (by decide)).1
    have y55 : y ((a+5),(b+5)) = (1-p) := (f 5 5 (by decide)).2
    have x66 : x ((a+6),(b+6)) = (1-p) := (f 6 6 (by decide)).1
    have y66 : y ((a+6),(b+6)) = (1-p) := (f 6 6 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (vertical hm h (s.slot10)).mpr
    have eq (w : ℤ) (hl : (b+4) ≤ w) (hr : w ≤ (b+5)) : y (a+5,w) = (1-p) := by
      rcases (show w = (b+4) ∨ w = (b+5) by omega) with hw|hw <;> subst w
      · exact (f 5 4 (by decide)).2
      · exact (f 5 5 (by decide)).2
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (horizontal hm h (s.slot11)).mpr
    have eq (w : ℤ) (hl : (a+1) ≤ w) (hr : w ≤ (a+6)) : x (w,b+9) = (q-1) := by
      rcases (show w = (a+1) ∨ w = (a+2) ∨ w = (a+3) ∨ w = (a+4) ∨ w = (a+5) ∨ w = (a+6) by omega) with hw|hw|hw|hw|hw|hw <;> subst w
      · exact (f 1 9 (by decide)).1
      · exact (f 2 9 (by decide)).1
      · exact (f 3 9 (by decide)).1
      · exact (f 4 9 (by decide)).1
      · exact (f 5 9 (by decide)).1
      · exact (f 6 9 (by decide)).1
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (fall_iff hm h (s.slot12)).mpr
    have x69 : x ((a+6),(b+9)) = (q-1) := (f 6 9 (by decide)).1
    have y69 : y ((a+6),(b+9)) = (1-q) := (f 6 9 (by decide)).2
    have x78 : x ((a+7),(b+8)) = (q-1) := (f 7 8 (by decide)).1
    have y78 : y ((a+7),(b+8)) = (1-q) := (f 7 8 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (vertical hm h (s.slot13)).mpr
    have eq (w : ℤ) (hl : (b+4) ≤ w) (hr : w ≤ (b+8)) : y (a+7,w) = (1-q) := by
      rcases (show w = (b+4) ∨ w = (b+5) ∨ w = (b+6) ∨ w = (b+7) ∨ w = (b+8) by omega) with hw|hw|hw|hw|hw <;> subst w
      · exact (f 7 4 (by decide)).2
      · exact (f 7 5 (by decide)).2
      · exact (f 7 6 (by decide)).2
      · exact (f 7 7 (by decide)).2
      · exact (f 7 8 (by decide)).2
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
  · apply (rise_iff hm h (s.slot14)).mpr
    have x63 : x ((a+6),(b+3)) = (1-q) := (f 6 3 (by decide)).1
    have y63 : y ((a+6),(b+3)) = (1-q) := (f 6 3 (by decide)).2
    have x74 : x ((a+7),(b+4)) = (1-q) := (f 7 4 (by decide)).1
    have y74 : y ((a+7),(b+4)) = (1-q) := (f 7 4 (by decide)).2
    simp only [add_sub_assoc, show (2:ℤ)-1 = 1 by decide, show (3:ℤ)-1 = 2 by decide, show (4:ℤ)-1 = 3 by decide, show (5:ℤ)-1 = 4 by decide, show (6:ℤ)-1 = 5 by decide, show (7:ℤ)-1 = 6 by decide, show (8:ℤ)-1 = 7 by decide, show (9:ℤ)-1 = 8 by decide]
    omega
  · apply (horizontal hm h (s.slot15)).mpr
    have eq (w : ℤ) (hl : (a+5) ≤ w) (hr : w ≤ (a+6)) : x (w,b+3) = (1-q) := by
      rcases (show w = (a+5) ∨ w = (a+6) by omega) with hw|hw <;> subst w
      · exact (f 5 3 (by decide)).1
      · exact (f 6 3 (by decide)).1
    intro u v hu huv hv
    rw [eq u hu (by omega),eq v (by omega) hv]
end SmallCover.Draft.Mesh
