import SmallCover.Draft.Connectors

/-! The four special chains at a readout. Each of these has m+1
or 2m+1 tiles. Its final vertex lies one step past the final start. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1400000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

variable {a b : ℤ}

def wellTinted (P : Policy m B) (a b : ℤ) :=
  ∀ ⦃x y⦄, P.accepts x y → ∃ p q, (1 ≤ p ∧ p ≤ m) ∧ (1 ≤ q ∧ q ≤ m) ∧ tinted x y a b m p q

def readRow (m a b : ℤ) := strand m ((a+7),(b+1)) ((a+8),b) 0 (m+1)
  (fun d => pt m ((a+8),(b+1)) d 1) (fun d => pt m ((a+8),(b+1)) d 1)

theorem readRow_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (readRow m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : ((a+7),(b+1)) ∈ B := by simpa only [add_zero] using pat.on 7 1 (by decide)
  have hb : ((a+8),b) ∈ B := by simpa only [add_zero] using pat.on 8 0 (by decide)
  unfold readRow
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox,tile,pt]
    omega
  intro x y h
  obtain ⟨p,q,hp,hq,f⟩ := color h
  have x71 : x ((a+7),(b+1)) = p := by
    simpa only [add_zero] using (show x (a+7,b+1) = p from (f 7 1 (by decide)).1)
  have y71 : y ((a+7),(b+1)) = 0 := by
    simpa only [add_zero] using (show y (a+7,b+1) = 0 from (f 7 1 (by decide)).2)
  have x80 : x ((a+8),b) = p := by
    simpa only [add_zero] using (show x (a+8,b+0) = p from (f 8 0 (by decide)).1)
  have y80 : y ((a+8),b) = m := by
    simpa only [add_zero] using (show y (a+8,b+0) = m from (f 8 0 (by decide)).2)
  refine ⟨p,by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint,fitsTile,withinBox,tile,footprint,place,pt,add_mul,one_mul]
    omega

theorem readRow_houses (m a b : ℤ) : houses (readRow m a b) (band 0 m (fun d => pt m ((a+8),(b+1)) d 1)) := by
  rintro _ ⟨d,h,g,rfl⟩
  exact has_tile (strand_tile _ _ _ _ h (by omega))

def jumpRow (m a b : ℤ) := strand m ((a+8),b) ((a+9),(b+1)) (-m) (m+1)
  (fun d => pt m ((a+9),(b+1)) (d+1) d) (fun d => pt m ((a+9),(b+1)) (d+1) d)

theorem jumpRow_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (jumpRow m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : ((a+8),b) ∈ B := by simpa only [add_zero] using pat.on 8 0 (by decide)
  have hb : ((a+9),(b+1)) ∈ B := by simpa only [add_zero] using pat.on 9 1 (by decide)
  unfold jumpRow
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox,tile,pt]
    omega
  intro x y h
  obtain ⟨p,q,hp,hq,f⟩ := color h
  have x80 : x ((a+8),b) = p := by
    simpa only [add_zero] using (show x (a+8,b+0) = p from (f 8 0 (by decide)).1)
  have y80 : y ((a+8),b) = m := by
    simpa only [add_zero] using (show y (a+8,b+0) = m from (f 8 0 (by decide)).2)
  have x91 : x ((a+9),(b+1)) = p := by
    simpa only [add_zero] using (show x (a+9,b+1) = p from (f 9 1 (by decide)).1)
  have y91 : y ((a+9),(b+1)) = (p-1) := by
    simpa only [add_zero] using (show y (a+9,b+1) = (p-1) from (f 9 1 (by decide)).2)
  refine ⟨(p-1),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint,fitsTile,withinBox,tile,footprint,place,pt,add_mul,one_mul]
    omega

theorem jumpRow_houses (m a b : ℤ) : houses (jumpRow m a b) (band (-m) m (fun d => pt m ((a+9),(b+1)) (d+1) d)) := by
  rintro _ ⟨d,h,g,rfl⟩
  exact has_tile (strand_tile _ _ _ _ h (by omega))

def readCol (m a b : ℤ) := strand m ((a+1),(b+7)) (a,(b+8)) 0 (m+1)
  (fun d => pt m ((a+1),(b+8)) 1 d) (fun d => pt m ((a+1),(b+8)) 1 d)

theorem readCol_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (readCol m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : ((a+1),(b+7)) ∈ B := by simpa only [add_zero] using pat.on 1 7 (by decide)
  have hb : (a,(b+8)) ∈ B := by simpa only [add_zero] using pat.on 0 8 (by decide)
  unfold readCol
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox,tile,pt]
    omega
  intro x y h
  obtain ⟨p,q,hp,hq,f⟩ := color h
  have x17 : x ((a+1),(b+7)) = 0 := by
    simpa only [add_zero] using (show x (a+1,b+7) = 0 from (f 1 7 (by decide)).1)
  have y17 : y ((a+1),(b+7)) = q := by
    simpa only [add_zero] using (show y (a+1,b+7) = q from (f 1 7 (by decide)).2)
  have x08 : x (a,(b+8)) = m := by
    simpa only [add_zero] using (show x (a+0,b+8) = m from (f 0 8 (by decide)).1)
  have y08 : y (a,(b+8)) = q := by
    simpa only [add_zero] using (show y (a+0,b+8) = q from (f 0 8 (by decide)).2)
  refine ⟨q,by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint,fitsTile,withinBox,tile,footprint,place,pt,add_mul,one_mul]
    omega

theorem readCol_houses (m a b : ℤ) : houses (readCol m a b) (band 0 m (fun d => pt m ((a+1),(b+8)) 1 d)) := by
  rintro _ ⟨d,h,g,rfl⟩
  exact has_tile (strand_tile _ _ _ _ h (by omega))

def jumpCol (m a b : ℤ) := strand m (a,(b+8)) ((a+1),(b+9)) (-m) (m+1)
  (fun d => pt m ((a+1),(b+9)) d (d+1)) (fun d => pt m ((a+1),(b+9)) d (d+1))

theorem jumpCol_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (jumpCol m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : (a,(b+8)) ∈ B := by simpa only [add_zero] using pat.on 0 8 (by decide)
  have hb : ((a+1),(b+9)) ∈ B := by simpa only [add_zero] using pat.on 1 9 (by decide)
  unfold jumpCol
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox,tile,pt]
    omega
  intro x y h
  obtain ⟨p,q,hp,hq,f⟩ := color h
  have x08 : x (a,(b+8)) = m := by
    simpa only [add_zero] using (show x (a+0,b+8) = m from (f 0 8 (by decide)).1)
  have y08 : y (a,(b+8)) = q := by
    simpa only [add_zero] using (show y (a+0,b+8) = q from (f 0 8 (by decide)).2)
  have x19 : x ((a+1),(b+9)) = (q-1) := by
    simpa only [add_zero] using (show x (a+1,b+9) = (q-1) from (f 1 9 (by decide)).1)
  have y19 : y ((a+1),(b+9)) = q := by
    simpa only [add_zero] using (show y (a+1,b+9) = q from (f 1 9 (by decide)).2)
  refine ⟨(q-1),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint,fitsTile,withinBox,tile,footprint,place,pt,add_mul,one_mul]
    omega

theorem jumpCol_houses (m a b : ℤ) : houses (jumpCol m a b) (band (-m) m (fun d => pt m ((a+1),(b+9)) d (d+1))) := by
  rintro _ ⟨d,h,g,rfl⟩
  exact has_tile (strand_tile _ _ _ _ h (by omega))

def pin70 (m a b : ℤ) := pin m ((a+7),b) (ver m (a+7) b 0)

theorem pin70_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (pin70 m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : ((a+7),b) ∈ B := by simpa only [add_zero] using pat.on 7 0 (by decide)
  apply pin_net ha
  intro x y h
  have g := P.bound h _ ha
  obtain ⟨p,q,_,_,f⟩ := color h
  have e : y ((a+7),b) = 0 := by
    simpa only [add_zero] using (show y (a+7,b+0) = 0 from (f 7 0 (by decide)).2)
  simp only [fitsTile,withinBox,footprint,place,tile,ver,pt]
  omega

def pin90 (m a b : ℤ) := pin m ((a+9),b) (ver m (a+9) b 0)

theorem pin90_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (pin90 m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : ((a+9),b) ∈ B := by simpa only [add_zero] using pat.on 9 0 (by decide)
  apply pin_net ha
  intro x y h
  have g := P.bound h _ ha
  obtain ⟨p,q,_,_,f⟩ := color h
  have e : y ((a+9),b) = 0 := by
    simpa only [add_zero] using (show y (a+9,b+0) = 0 from (f 9 0 (by decide)).2)
  simp only [fitsTile,withinBox,footprint,place,tile,ver,pt]
  omega

def pin07 (m a b : ℤ) := pin m (a,(b+7)) (hor m a (b+7) 0)

theorem pin07_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (pin07 m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : (a,(b+7)) ∈ B := by simpa only [add_zero] using pat.on 0 7 (by decide)
  apply pin_net ha
  intro x y h
  have g := P.bound h _ ha
  obtain ⟨p,q,_,_,f⟩ := color h
  have e : x (a,(b+7)) = 0 := by
    simpa only [add_zero] using (show x (a+0,b+7) = 0 from (f 0 7 (by decide)).1)
  simp only [fitsTile,withinBox,footprint,place,tile,hor,pt]
  omega

def pin09 (m a b : ℤ) := pin m (a,(b+9)) (hor m a (b+9) 0)

theorem pin09_net (pat : Patch B a b) (color : wellTinted P a b) : Net P (pin09 m a b) := by
  have big := P.big
  have scale := scale_bounds big
  have ha : (a,(b+9)) ∈ B := by simpa only [add_zero] using pat.on 0 9 (by decide)
  apply pin_net ha
  intro x y h
  have g := P.bound h _ ha
  obtain ⟨p,q,_,_,f⟩ := color h
  have e : x (a,(b+9)) = 0 := by
    simpa only [add_zero] using (show x (a+0,b+9) = 0 from (f 0 9 (by decide)).1)
  simp only [fitsTile,withinBox,footprint,place,tile,hor,pt]
  omega


end SmallCover.Draft.Mesh
