import SmallCover.Draft.Instance

/-! The real, closed-square statement at the tester, including every
edge of the one missing open cell. The variables u,v are measured from
the common corner of the four blocks, in units of the mesh. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Gadgets
set_option maxHeartbeats 1200000

def testCover (m a b : ℤ) (x y : Signal) (u v : ℝ) :=
  let w : Plane := (((a:ℝ)+5)*(len m:ℝ)+u,((b:ℝ)+4)*(len m:ℝ)+v)
  Sq (len m) (realPt (place m x y (a+4,b+3))) w ∨
  Sq (len m) (realPt (place m x y (a+5,b+3))) w ∨
  Sq (len m) (realPt (place m x y (a+4,b+4))) w ∨
  Sq (len m) (realPt (place m x y (a+5,b+4))) w

theorem open_hole {m p q a b : ℤ} {x y : Signal} (hm : 4 ≤ m)
    (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m) (f : tinted x y a b m p q)
    (u v : ℝ) (hu : -(m:ℝ) ≤ u ∧ u ≤ 0) (hv : -(m:ℝ) ≤ v ∧ v ≤ 0) :
    ¬testCover m a b x y u v ↔
      -(q:ℝ) < u ∧ u < 1-(q:ℝ) ∧ -(p:ℝ) < v ∧ v < 1-(p:ℝ) := by
  have x43 : x (a+4,b+3) = 0 := (f 4 3 (by decide)).1
  have y43 : y (a+4,b+3) = -p := (f 4 3 (by decide)).2
  have x53 : x (a+5,b+3) = 1-q := (f 5 3 (by decide)).1
  have y53 : y (a+5,b+3) = 0 := (f 5 3 (by decide)).2
  have x44 : x (a+4,b+4) = -q := (f 4 4 (by decide)).1
  have y44 : y (a+4,b+4) = -m := (f 4 4 (by decide)).2
  have x54 : x (a+5,b+4) = -m := (f 5 4 (by decide)).1
  have y54 : y (a+5,b+4) = 1-p := (f 5 4 (by decide)).2
  have H : 2*(m:ℝ) ≤ (len m:ℝ) := by
    have := scale_bounds hm
    exact_mod_cast (show 2*m ≤ len m by omega)
  have P : (1:ℝ) ≤ p ∧ (p:ℝ) ≤ m := by exact_mod_cast hp
  have Q : (1:ℝ) ≤ q ∧ (q:ℝ) ≤ m := by exact_mod_cast hq
  simp only [testCover,Sq,realPt,place,pt,x43,y43,x53,y53,x44,y44,x54,y54]
  push_cast
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_⟩ <;> by_contra! g <;> apply h
    · right; right; left; constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]
    · right; left; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · left; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    · right; right; right; exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3,h4⟩ (w|w|w|w) <;> linarith

theorem realized_testers {m k : ℕ} {G : ℤ → ℤ → Prop} (hm : 4 ≤ m) (c : Clique G m k) :
    ∃ (p : Fin k → ℤ) (x y : Signal), (∀ i, 1 ≤ p i ∧ p i ≤ m) ∧
      (∀ i j, allowed G i j (p i) (p j)) ∧ bounded m (blocks k) x y ∧
      Served m (blocks k) x y (points G m k) ∧
      ∀ (i j : Fin k) (u v : ℝ), -(m:ℝ) ≤ u ∧ u ≤ 0 → -(m:ℝ) ≤ v ∧ v ≤ 0 →
        (¬testCover m (o j) (o i) x y u v ↔
        -(p j:ℝ) < u ∧ u < 1-(p j:ℝ) ∧ -(p i:ℝ) < v ∧ v < 1-(p i:ℝ)) := by
  obtain ⟨p,hp,_,adj⟩ := c
  have big : 4 ≤ (m : ℤ) := by omega
  obtain ⟨x,y,h,r,s,t⟩ := coloring big hp
  have good (i j : Fin k) : allowed G i j (p i) (p j) := by
    unfold allowed
    split
    · next he => rw [he]
    · next ne => exact adj i j ne
  refine ⟨p,x,y,hp,good,h,?_,?_⟩
  · simp only [points,union_iff,all_iff]
    refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
    · rintro _ ⟨a,ha,u,v,hc,rfl⟩
      exact ⟨a,ha,own big h a ha u v hc⟩
    · intro i
      have := hp i
      exact loop_complete big h (grid_row i) (col:=false) (p:=p i) (by simp; omega) (r i)
    · intro j
      have := hp j
      exact loop_complete big h (grid_col j) (col:=true) (p:=-p j) (by simp; omega) (s j)
    · intro i j
      exact ⟨union_iff.mp (read_complete big (hp i) (hp j) h (grid_patch i j) (t i j)),
        tester_complete big h (grid_patch i j) (t i j) (good i j)⟩
  · intro i j u v hu hv
    exact open_hole big (hp i) (hp j) (t i j) u v (by simpa using hu) (by simpa using hv)
end SmallCover.Draft.Mesh
