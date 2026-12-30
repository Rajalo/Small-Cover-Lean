import SmallCover.Draft.Routes

/-! The readouts, shifted diagonals, and forbidden tile starts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Gadgets
set_option maxHeartbeats 1600000
variable {m a b p q : ℤ} {B : Finset Addr} {x y : Signal}

def band (l r : ℤ) (f : ℤ → Addr) : Set Addr :=
  {v | ∃ j, l ≤ j ∧ j ≤ r ∧ f j = v}

theorem band_iff {l r : ℤ} {f : ℤ → Addr} : Served m B x y (band l r f) ↔
    ∀ j, l ≤ j → j ≤ r → coversAt m B x y (f j) :=
  ⟨fun h j hj hj' => h _ ⟨j,hj,hj',rfl⟩,by rintro h _ ⟨j,hj,hj',rfl⟩; exact h j hj hj'⟩

def reads (m a b : ℤ) : Set Addr :=
  {ver m (a+7) b 0} ∪ {ver m (a+9) b 0} ∪
  {hor m a (b+7) 0} ∪ {hor m a (b+9) 0} ∪
  band 0 m (fun d => pt m (a+8,b+1) d 1) ∪
  band (-m) m (fun d => pt m (a+9,b+1) (d+1) d) ∪
  band 0 m (fun d => pt m (a+1,b+8) 1 d) ∪
  band (-m) m (fun d => pt m (a+1,b+9) d (d+1))

def sample (x y : Signal) (a b : ℤ) : Test :=
  ⟨x (a+7,b+1), y (a+9,b+1), y (a+1,b+7), x (a+1,b+9),
    y (a+4,b+3), x (a+5,b+3), x (a+4,b+4), y (a+5,b+4)⟩


theorem read_sound (hm : 4 ≤ m) (h : bounded m B x y) (s : Patch B a b)
    (hp : 1 ≤ p) (hq : 1 ≤ q) (row : x (a+8,b) = p) (col : y (a,b+8) = q)
    (hc : Served m B x y (reads m a b ∪ routes m a b)) :
    routed m p q (sample x y a b) := by
  obtain ⟨r,c⟩ := union_iff.mp hc
  obtain ⟨A,C,D,E⟩ := routed_offsets hm h s c
  simp only [reads, union_iff, single_iff, band_iff] at r
  obtain ⟨⟨⟨⟨⟨⟨⟨b1,b2⟩,b3⟩,b4⟩,c1⟩,c2⟩,c3⟩,c4⟩ := r
  have off7m1 : ((a+7),(b-1)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (7) (-1) (by decide)
  have edge1 := ((at_v hm h (a+7) b (d:=0) (by unfold near; omega)).mp b1).resolve_left (fun z => off7m1 z.1)
  have off9m1 : ((a+9),(b-1)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (9) (-1) (by decide)
  have edge2 := ((at_v hm h (a+9) b (d:=0) (by unfold near; omega)).mp b2).resolve_left (fun z => off9m1 z.1)
  have offm17 : ((a-1),(b+7)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (-1) (7) (by decide)
  have edge3 := ((at_h hm h a (b+7) (d:=0) (by unfold near; omega)).mp b3).resolve_left (fun z => offm17 z.1)
  have offm19 : ((a-1),(b+9)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (-1) (9) (by decide)
  have edge4 := ((at_h hm h a (b+9) (d:=0) (by unfold near; omega)).mp b4).resolve_left (fun z => offm19 z.1)
  have off81 : ((a+8),(b+1)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (8) (1) (by decide)
  have off18 : ((a+1),(b+8)) ∉ B := by simpa only [add_zero, sub_eq_add_neg] using s.off (1) (8) (by decide)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,A,E,C,D⟩ <;> intro d hl hr
  · have g := (at_corner hm h (a+8) (b+1) (s:=d) (t:=1) (by unfold near; omega) (by unfold near; omega)).mp (c1 d hl hr)
    simp only [four, show a+8-1 = (a+7) by omega, show b+1-1 = b by omega, off81, off18, false_and, or_false, false_or] at g
    simp only [sample]
    omega
  · have g := (at_corner hm h (a+9) (b+1) (s:=(d+1)) (t:=d) (by unfold near; omega) (by unfold near; omega)).mp (c2 d hl hr)
    simp only [four, show a+9-1 = (a+8) by omega, show b+1-1 = b by omega, off81, off18, false_and, or_false, false_or] at g
    simp only [sample]
    omega
  · have g := (at_corner hm h (a+1) (b+8) (s:=1) (t:=d) (by unfold near; omega) (by unfold near; omega)).mp (c3 d hl hr)
    simp only [four, show a+1-1 = a by omega, show b+8-1 = (b+7) by omega, off81, off18, false_and, or_false, false_or] at g
    simp only [sample]
    omega
  · have g := (at_corner hm h (a+1) (b+9) (s:=d) (t:=(d+1)) (by unfold near; omega) (by unfold near; omega)).mp (c4 d hl hr)
    simp only [four, show a+1-1 = a by omega, show b+9-1 = (b+8) by omega, off81, off18, false_and, or_false, false_or] at g
    simp only [sample]
    omega

theorem read_complete (hm : 4 ≤ m) (hp : 1 ≤ p ∧ p ≤ m) (hq : 1 ≤ q ∧ q ≤ m)
    (h : bounded m B x y) (s : Patch B a b) (f : tinted x y a b m p q) :
    Served m B x y (reads m a b ∪ routes m a b) := by
  refine union_iff.mpr ⟨?_,routes_complete hm h s f⟩
  simp only [reads, union_iff, single_iff, band_iff]
  have on70 : ((a+7),b) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (7) (0) (by decide)
  have y70 : y ((a+7),b) = 0 := by
    simpa only [add_zero] using (show y (a+7,b+0) = 0 from (f 7 0 (by decide)).2)
  have on90 : ((a+9),b) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (9) (0) (by decide)
  have y90 : y ((a+9),b) = 0 := by
    simpa only [add_zero] using (show y (a+9,b+0) = 0 from (f 9 0 (by decide)).2)
  have on07 : (a,(b+7)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (0) (7) (by decide)
  have x07 : x (a,(b+7)) = 0 := by
    simpa only [add_zero] using (show x (a+0,b+7) = 0 from (f 0 7 (by decide)).1)
  have on09 : (a,(b+9)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (0) (9) (by decide)
  have x09 : x (a,(b+9)) = 0 := by
    simpa only [add_zero] using (show x (a+0,b+9) = 0 from (f 0 9 (by decide)).1)
  have on71 : ((a+7),(b+1)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (7) (1) (by decide)
  have x71 : x ((a+7),(b+1)) = p := by
    simpa only [add_zero] using (show x (a+7,b+1) = p from (f 7 1 (by decide)).1)
  have y71 : y ((a+7),(b+1)) = 0 := by
    simpa only [add_zero] using (show y (a+7,b+1) = 0 from (f 7 1 (by decide)).2)
  have on80 : ((a+8),b) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (8) (0) (by decide)
  have x80 : x ((a+8),b) = p := by
    simpa only [add_zero] using (show x (a+8,b+0) = p from (f 8 0 (by decide)).1)
  have y80 : y ((a+8),b) = m := by
    simpa only [add_zero] using (show y (a+8,b+0) = m from (f 8 0 (by decide)).2)
  have on91 : ((a+9),(b+1)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (9) (1) (by decide)
  have x91 : x ((a+9),(b+1)) = p := by
    simpa only [add_zero] using (show x (a+9,b+1) = p from (f 9 1 (by decide)).1)
  have y91 : y ((a+9),(b+1)) = (p-1) := by
    simpa only [add_zero] using (show y (a+9,b+1) = (p-1) from (f 9 1 (by decide)).2)
  have on17 : ((a+1),(b+7)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (1) (7) (by decide)
  have x17 : x ((a+1),(b+7)) = 0 := by
    simpa only [add_zero] using (show x (a+1,b+7) = 0 from (f 1 7 (by decide)).1)
  have y17 : y ((a+1),(b+7)) = q := by
    simpa only [add_zero] using (show y (a+1,b+7) = q from (f 1 7 (by decide)).2)
  have on08 : (a,(b+8)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (0) (8) (by decide)
  have x08 : x (a,(b+8)) = m := by
    simpa only [add_zero] using (show x (a+0,b+8) = m from (f 0 8 (by decide)).1)
  have y08 : y (a,(b+8)) = q := by
    simpa only [add_zero] using (show y (a+0,b+8) = q from (f 0 8 (by decide)).2)
  have on19 : ((a+1),(b+9)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (1) (9) (by decide)
  have x19 : x ((a+1),(b+9)) = (q-1) := by
    simpa only [add_zero] using (show x (a+1,b+9) = (q-1) from (f 1 9 (by decide)).1)
  have y19 : y ((a+1),(b+9)) = q := by
    simpa only [add_zero] using (show y (a+1,b+9) = q from (f 1 9 (by decide)).2)
  refine ⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (at_v hm h (a+7) b (d:=0) (by unfold near; omega)).mpr (.inr ⟨on70,by omega⟩)
  · exact (at_v hm h (a+9) b (d:=0) (by unfold near; omega)).mpr (.inr ⟨on90,by omega⟩)
  · exact (at_h hm h a (b+7) (d:=0) (by unfold near; omega)).mpr (.inr ⟨on07,by omega⟩)
  · exact (at_h hm h a (b+9) (d:=0) (by unfold near; omega)).mpr (.inr ⟨on09,by omega⟩)
  · intro d hl hr
    apply (at_corner hm h (a+8) (b+1) (s:=d) (t:=1) (by unfold near; omega) (by unfold near; omega)).mpr
    simp only [four, show a+8-1 = (a+7) by omega, show b+1-1 = b by omega, on71, on80, on91, on17, on08, on19, true_and]
    omega
  · intro d hl hr
    apply (at_corner hm h (a+9) (b+1) (s:=(d+1)) (t:=d) (by unfold near; omega) (by unfold near; omega)).mpr
    simp only [four, show a+9-1 = (a+8) by omega, show b+1-1 = b by omega, on71, on80, on91, on17, on08, on19, true_and]
    omega
  · intro d hl hr
    apply (at_corner hm h (a+1) (b+8) (s:=1) (t:=d) (by unfold near; omega) (by unfold near; omega)).mpr
    simp only [four, show a+1-1 = a by omega, show b+8-1 = (b+7) by omega, on71, on80, on91, on17, on08, on19, true_and]
    omega
  · intro d hl hr
    apply (at_corner hm h (a+1) (b+9) (s:=d) (t:=(d+1)) (by unfold near; omega) (by unfold near; omega)).mpr
    simp only [four, show a+1-1 = a by omega, show b+9-1 = (b+8) by omega, on71, on80, on91, on17, on08, on19, true_and]
    omega

def demands (m a b : ℤ) (ok : ℤ → ℤ → Prop) : Set Addr :=
  {v | ∃ i j, 1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ m ∧ ¬ok i j ∧ pt m (a+5,b+4) (-j) (-i) = v}

theorem tester_sound (hm : 4 ≤ m) (h : bounded m B x y)
    {ok : ℤ → ℤ → Prop} (c : Served m B x y (demands m a b ok)) (i j : ℤ)
    (hi : 1 ≤ i) (hi' : i ≤ m) (hj : 1 ≤ j) (hj' : j ≤ m) (bad : ¬ok i j) :
    strips (sample x y a b) i j := by
  have g := (at_corner hm h (a+5) (b+4) (s:=-j) (t:=-i) (by unfold near; omega)
    (by unfold near; omega)).mp (c _ ⟨i,j,hi,hi',hj,hj',bad,rfl⟩)
  simp only [four, show a+5-1 = a+4 by omega, show b+4-1 = b+3 by omega] at g
  rcases g with w | w | w | w
  · exact .inl w.2.2
  · exact .inr (.inl w.2.1)
  · exact .inr (.inr (.inl w.2.1))
  · exact .inr (.inr (.inr w.2.2))

theorem tester_complete (hm : 4 ≤ m) (h : bounded m B x y)
    (s : Patch B a b) (f : tinted x y a b m p q) {ok : ℤ → ℤ → Prop}
    (good : ok p q) : Served m B x y (demands m a b ok) := by
  rintro _ ⟨i,j,hi,hi',hj,hj',bad,rfl⟩
  have hole : strips (canonical p q) i j := (unique_hole ..).mpr (by
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact bad good)
  simp only [strips, canonical] at hole
  have on43 : ((a+4),(b+3)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (4) (3) (by decide)
  have x43 : x ((a+4),(b+3)) = 0 := by
    simpa only [add_zero] using (show x (a+4,b+3) = 0 from (f 4 3 (by decide)).1)
  have y43 : y ((a+4),(b+3)) = (-p) := by
    simpa only [add_zero] using (show y (a+4,b+3) = (-p) from (f 4 3 (by decide)).2)
  have on53 : ((a+5),(b+3)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (5) (3) (by decide)
  have x53 : x ((a+5),(b+3)) = (1-q) := by
    simpa only [add_zero] using (show x (a+5,b+3) = (1-q) from (f 5 3 (by decide)).1)
  have y53 : y ((a+5),(b+3)) = 0 := by
    simpa only [add_zero] using (show y (a+5,b+3) = 0 from (f 5 3 (by decide)).2)
  have on44 : ((a+4),(b+4)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (4) (4) (by decide)
  have x44 : x ((a+4),(b+4)) = (-q) := by
    simpa only [add_zero] using (show x (a+4,b+4) = (-q) from (f 4 4 (by decide)).1)
  have y44 : y ((a+4),(b+4)) = (-m) := by
    simpa only [add_zero] using (show y (a+4,b+4) = (-m) from (f 4 4 (by decide)).2)
  have on54 : ((a+5),(b+4)) ∈ B := by simpa only [add_zero, sub_eq_add_neg] using s.on (5) (4) (by decide)
  have x54 : x ((a+5),(b+4)) = (-m) := by
    simpa only [add_zero] using (show x (a+5,b+4) = (-m) from (f 5 4 (by decide)).1)
  have y54 : y ((a+5),(b+4)) = (1-p) := by
    simpa only [add_zero] using (show y (a+5,b+4) = (1-p) from (f 5 4 (by decide)).2)

  apply (at_corner hm h (a+5) (b+4) (s:=-j) (t:=-i) (by unfold near; omega)
    (by unfold near; omega)).mpr
  simp only [four, show a+5-1 = a+4 by omega, show b+4-1 = b+3 by omega,
    on43,on53,on44,on54,true_and]
  omega
end SmallCover.Draft.Mesh
