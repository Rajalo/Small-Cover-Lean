import SmallCover.Draft.Skeleton
import SmallCover.Draft.Strips

/-! A fixed, finite tester complex. Its four parts depend on the
selected pair. They meet fixed, assignment-independent attachment
vertices even if the corresponding strip has zero width. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000
variable {m a b p q : ℤ} {ok : ℤ → ℤ → Prop} {x y : Signal}

inductive Bank where
  | south | east | west | north

def window (m a b : ℤ) : Rect :=
  (pt m (a+5,b+4) (-m) (-m),pt m (a+5,b+4) 0 0)

def region (m a b p q : ℤ) : Bank → Rect
  | .south => (pt m (a+5,b+4) (-m) (-m),pt m (a+5,b+4) 0 (-p))
  | .east  => (pt m (a+5,b+4) (1-q) (-m),pt m (a+5,b+4) 0 0)
  | .west  => (pt m (a+5,b+4) (-m) (-m),pt m (a+5,b+4) (-q) 0)
  | .north => (pt m (a+5,b+4) (-m) (1-p),pt m (a+5,b+4) 0 0)

def testerBlock (a b : ℤ) : Bank → Addr
  | .south => (a+4,b+3)
  | .east  => (a+5,b+3)
  | .west  => (a+4,b+4)
  | .north => (a+5,b+4)

def socket (m a b : ℤ) : Bank → Addr
  | .south => pt m (a+5,b+4) (-m) (-m)
  | .east  => pt m (a+5,b+4) 0 (-m)
  | .west  => pt m (a+5,b+4) (-m) 0
  | .north => pt m (a+5,b+4) 0 0

def testerMesh (m a b : ℤ) (ok : ℤ → ℤ → Prop) :=
  skeleton (window m a b) (demands m a b ok)
def portion (m a b p q : ℤ) (ok : ℤ → ℤ → Prop) (s : Bank) :=
  skeleton (region m a b p q s) (demands m a b ok)

theorem tester_base (hm : 4 ≤ m) (a b : ℤ) (ok : ℤ → ℤ → Prop) :
    (testerMesh m a b ok).Finite ∧ ordered (testerMesh m a b ok) ∧
    IsConnected (material (testerMesh m a b ok)) ∧
    tiles (demands m a b ok) ⊆ material (testerMesh m a b ok) := by
  refine ⟨skeleton_finite ..,skeleton_ordered _ _,
    skeleton_connected (by simp only [valid,window,pt]; omega) _,?_⟩
  intro w h
  obtain ⟨_,⟨z,hz,rfl⟩,hw⟩ := mem_iUnion₂.mp h
  apply skeleton_tile hz _ hw
  obtain ⟨i,j,hi,hi',hj,hj',_,rfl⟩ := hz
  simp only [withinBox,tile,window,pt]
  omega

theorem strip_valid (a b : ℤ) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m) (s : Bank) :
    valid (region m a b p q s) ∧ withinBox (region m a b p q s) (window m a b) ∧
    withinBox (socket m a b s,socket m a b s) (region m a b p q s) := by
  cases s <;> simp only [valid,region,window,socket,withinBox,pt] <;> omega

theorem tester_split (a b : ℤ) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (good : ok p q) :
    testerMesh m a b ok = ⋃ s, portion m a b p q ok s := by
  apply Subset.antisymm
  · intro f hf
    obtain ⟨v,g,h⟩ := hf
    have sub : ∃ s, withinBox f (region m a b p q s) := by
      by_contra bad
      have no (s : Bank) : ¬withinBox f (region m a b p q s) := fun w => bad ⟨s,w⟩
      have hs := no .south
      have he := no .east
      have hw := no .west
      have hn := no .north
      simp only [valid,withinBox,region,window,pt] at hs he hw hn g v
      rcases h with h|h|⟨z,⟨i,j,_,_,_,_,badPair,rfl⟩,w⟩
      · omega
      · omega
      · simp only [withinBox,tile,pt] at w
        have eq : i = p ∧ j = q := by omega
        rw [eq.1,eq.2] at badPair
        exact badPair good
    obtain ⟨s,sub⟩ := sub
    exact mem_iUnion.mpr ⟨s,v,sub,h⟩
  · exact iUnion_subset fun s => skeleton_mono (strip_valid a b hp hq s).2.1

def footprint (m : ℤ) (u : Addr) : Rect := (u,(u.1+len m,u.2+len m))

theorem strip_fits (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (f : tinted x y a b m p q) (s : Bank) :
    withinBox (region m a b p q s) (footprint m (place m x y (testerBlock a b s))) := by
  have := scale_bounds hm
  have x43 : x (a+4,b+3) = 0 := (f 4 3 (by decide)).1
  have y43 : y (a+4,b+3) = -p := (f 4 3 (by decide)).2
  have x53 : x (a+5,b+3) = 1-q := (f 5 3 (by decide)).1
  have y53 : y (a+5,b+3) = 0 := (f 5 3 (by decide)).2
  have x44 : x (a+4,b+4) = -q := (f 4 4 (by decide)).1
  have y44 : y (a+4,b+4) = -m := (f 4 4 (by decide)).2
  have x54 : x (a+5,b+4) = -m := (f 5 4 (by decide)).1
  have y54 : y (a+5,b+4) = 1-p := (f 5 4 (by decide)).2
  cases s <;> simp only [withinBox,region,footprint,place,testerBlock,pt,
    x43,y43,x53,y53,x44,y44,x54,y54,add_mul] <;> omega

theorem tester_portion (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (f : tinted x y a b m p q) (ok : ℤ → ℤ → Prop) (s : Bank) :
    let J := portion m a b p q ok s
    J.Finite ∧ ordered J ∧ IsConnected (material J) ∧
    realPt (socket m a b s) ∈ material J ∧
    material J ⊆ box (footprint m (place m x y (testerBlock a b s))) := by
  obtain ⟨validR,_,w⟩ := strip_valid a b hp hq s
  refine ⟨skeleton_finite ..,skeleton_ordered _ _,skeleton_connected validR _,?_,
    (skeleton_bound ..).trans (within_subset (strip_fits hm hp hq f s))⟩
  have v : valid (socket m a b s,socket m a b s) := ⟨le_rfl,le_rfl⟩
  exact mem_iUnion₂.mpr ⟨_,⟨v,w,.inl rfl⟩,corner_mem v⟩
end SmallCover.Draft.Mesh
