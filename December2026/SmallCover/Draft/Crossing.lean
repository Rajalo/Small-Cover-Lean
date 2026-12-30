import SmallCover.Draft.Inner

/-! All four wires, two short main-loop runs, the readout chains, the
four boundary pins, and the attached tester. The order of gluing follows
each wire outwards from its terminal tester block. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 2500000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

variable {a b : ℤ} {ok : ℤ → ℤ → Prop}

def crossing (m a b : ℤ) (ok : ℤ → ℤ → Prop) :=
  glued m a b ok ∪
  alongY m (a+4) (b+2) (b+3) ∪
  falling m (a+5) (b+2) ∪
  alongX m (b+1) (a+5) (a+7) ∪
  alongX m (b+4) (a+2) (a+4) ∪
  falling m (a+2) (b+5) ∪
  alongY m (a+1) (b+5) (b+7) ∪
  alongY m (a+5) (b+4) (b+5) ∪
  rising m (a+6) (b+6) ∪
  alongX m (b+6) (a+6) (a+8) ∪
  falling m (a+9) (b+6) ∪
  alongY m (a+9) (b+1) (b+5) ∪
  alongX m (b+3) (a+5) (a+6) ∪
  rising m (a+7) (b+4) ∪
  alongY m (a+7) (b+4) (b+8) ∪
  falling m (a+7) (b+9) ∪
  alongX m (b+9) (a+1) (a+6) ∪
  readRow m a b ∪
  jumpRow m a b ∪
  readCol m a b ∪
  jumpCol m a b ∪
  alongX m b (a+7) (a+9) ∪
  alongY m a (b+7) (b+9) ∪
  pin70 m a b ∪
  pin90 m a b ∪
  pin07 m a b ∪
  pin09 m a b

theorem crossing_net (pat : Patch B a b) (test : compatibleTest P a b ok)
    (cov : required P (routes m a b)) : Net P (crossing m a b ok) := by
  have color := test.tint
  simp only [routes,req_union] at cov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0,c1⟩,c2⟩,c3⟩,c4⟩,c5⟩,c6⟩,c7⟩,c8⟩,c9⟩,c10⟩,c11⟩,c12⟩,c13⟩,c14⟩,c15⟩ := cov
  have n0 := glued_net pat test
  have n1 := n0.join (a:=((a+4),(b+3))) (alongY_net (by omega) pat.slot2 c2)
    (glued_core m a b ok .south)
    (alongY_core _ _ (by omega) (by omega))
  have n2 := n1.join (a:=((a+4),(b+2))) (falling_net pat.slot1 c1)
    (Or.inr (alongY_core _ _ (by omega) (by omega)))
    (by simpa only [show a+5-1 = (a+4) by omega] using (show core m (a+5-1,b+2) ∈ falling m (a+5) (b+2) from strand_left ..))
  have n3 := n2.join (a:=((a+5),(b+1))) (alongX_net (by omega) pat.slot0 c0)
    (Or.inr (by simpa only [show b+2-1 = (b+1) by omega] using (show core m (a+5,b+2-1) ∈ falling m (a+5) (b+2) from strand_right ..)))
    (alongX_core _ _ (by omega) (by omega))
  have n4 := n3.join (a:=((a+4),(b+4))) (alongX_net (by omega) pat.slot5 c5)
    (Or.inl (Or.inl (Or.inl (glued_core m a b ok .west))))
    (alongX_core _ _ (by omega) (by omega))
  have n5 := n4.join (a:=((a+2),(b+4))) (falling_net pat.slot4 c4)
    (Or.inr (alongX_core _ _ (by omega) (by omega)))
    (by simpa only [show b+5-1 = (b+4) by omega] using (show core m (a+2,b+5-1) ∈ falling m (a+2) (b+5) from strand_right ..))
  have n6 := n5.join (a:=((a+1),(b+5))) (alongY_net (by omega) pat.slot3 c3)
    (Or.inr (by simpa only [show a+2-1 = (a+1) by omega] using (show core m (a+2-1,b+5) ∈ falling m (a+2) (b+5) from strand_left ..)))
    (alongY_core _ _ (by omega) (by omega))
  have n7 := n6.join (a:=((a+5),(b+4))) (alongY_net (by omega) pat.slot10 c10)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (glued_core m a b ok .north)))))))
    (alongY_core _ _ (by omega) (by omega))
  have n8 := n7.join (a:=((a+5),(b+5))) (rising_net pat.slot9 c9)
    (Or.inr (alongY_core _ _ (by omega) (by omega)))
    (by simpa only [show a+6-1 = (a+5) by omega, show b+6-1 = (b+5) by omega] using (show core m (a+6-1,b+6-1) ∈ rising m (a+6) (b+6) from strand_left ..))
  have n9 := n8.join (a:=((a+6),(b+6))) (alongX_net (by omega) pat.slot8 c8)
    (Or.inr (strand_right ..))
    (alongX_core _ _ (by omega) (by omega))
  have n10 := n9.join (a:=((a+8),(b+6))) (falling_net pat.slot7 c7)
    (Or.inr (alongX_core _ _ (by omega) (by omega)))
    (by simpa only [show a+9-1 = (a+8) by omega] using (show core m (a+9-1,b+6) ∈ falling m (a+9) (b+6) from strand_left ..))
  have n11 := n10.join (a:=((a+9),(b+5))) (alongY_net (by omega) pat.slot6 c6)
    (Or.inr (by simpa only [show b+6-1 = (b+5) by omega] using (show core m (a+9,b+6-1) ∈ falling m (a+9) (b+6) from strand_right ..)))
    (alongY_core _ _ (by omega) (by omega))
  have n12 := n11.join (a:=((a+5),(b+3))) (alongX_net (by omega) pat.slot15 c15)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (glued_core m a b ok .east))))))))))))
    (alongX_core _ _ (by omega) (by omega))
  have n13 := n12.join (a:=((a+6),(b+3))) (rising_net pat.slot14 c14)
    (Or.inr (alongX_core _ _ (by omega) (by omega)))
    (by simpa only [show a+7-1 = (a+6) by omega, show b+4-1 = (b+3) by omega] using (show core m (a+7-1,b+4-1) ∈ rising m (a+7) (b+4) from strand_left ..))
  have n14 := n13.join (a:=((a+7),(b+4))) (alongY_net (by omega) pat.slot13 c13)
    (Or.inr (strand_right ..))
    (alongY_core _ _ (by omega) (by omega))
  have n15 := n14.join (a:=((a+7),(b+8))) (falling_net pat.slot12 c12)
    (Or.inr (alongY_core _ _ (by omega) (by omega)))
    (by simpa only [show b+9-1 = (b+8) by omega] using (show core m (a+7,b+9-1) ∈ falling m (a+7) (b+9) from strand_right ..))
  have n16 := n15.join (a:=((a+6),(b+9))) (alongX_net (by omega) pat.slot11 c11)
    (Or.inr (by simpa only [show a+7-1 = (a+6) by omega] using (show core m (a+7-1,b+9) ∈ falling m (a+7) (b+9) from strand_left ..)))
    (alongX_core _ _ (by omega) (by omega))
  have n17 := n16.join (a:=((a+7),(b+1))) (readRow_net pat color)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))))))
    (strand_left ..)
  have n18 := n17.join (a:=((a+8),b)) (jumpRow_net pat color)
    (Or.inr (strand_right ..))
    (strand_left ..)
  have n19 := n18.join (a:=((a+1),(b+7))) (readCol_net pat color)
    (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))
    (strand_left ..)
  have n20 := n19.join (a:=(a,(b+8))) (jumpCol_net pat color)
    (Or.inr (strand_right ..))
    (strand_left ..)
  have n21 := n20.join (a:=((a+8),b)) (shortX pat color)
    (Or.inl (Or.inl (Or.inr (strand_left ..))))
    (alongX_core _ _ (by omega) (by omega))
  have n22 := n21.join (a:=(a,(b+8))) (shortY pat color)
    (Or.inl (Or.inr (strand_left ..)))
    (alongY_core _ _ (by omega) (by omega))
  have n23 := n22.join (a:=((a+7),b)) (pin70_net pat color)
    (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))
    (pin_core ..)
  have n24 := n23.join (a:=((a+9),b)) (pin90_net pat color)
    (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega)))))
    (pin_core ..)
  have n25 := n24.join (a:=(a,(b+7))) (pin07_net pat color)
    (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))
    (pin_core ..)
  have n26 := n25.join (a:=(a,(b+9))) (pin09_net pat color)
    (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))
    (pin_core ..)
  exact n26

theorem crossing_core (m a b : ℤ) (ok : ℤ → ℤ → Prop) {u v : ℤ} (h : (u,v) ∈ pattern) :
    core m (a+u,b+v) ∈ crossing m a b ok := by
  simp only [pattern,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  · simp only [add_zero]
    exact Or.inl (Or.inr (pin_core ..))
  · simp only [add_zero]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))
  · simp only [add_zero]
    exact Or.inr (pin_core ..)
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (strand_left ..))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (strand_right ..)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show b+5-1 = (b+4) by omega] using (show core m (a+2,b+5-1) ∈ falling m (a+2) (b+5) from strand_right ..)))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show a+5-1 = (a+4) by omega] using (show core m (a+5-1,b+2) ∈ falling m (a+5) (b+2) from strand_left ..))))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega)))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show a+6-1 = (a+5) by omega, show b+6-1 = (b+5) by omega] using (show core m (a+6-1,b+6-1) ∈ rising m (a+6) (b+6) from strand_left ..))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega)))))))))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show a+7-1 = (a+6) by omega, show b+4-1 = (b+3) by omega] using (show core m (a+7-1,b+4-1) ∈ rising m (a+7) (b+4) from strand_left ..)))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega)))))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))))))))
  · simp only [add_zero]
    exact Or.inl (Or.inl (Or.inl (Or.inr (pin_core ..))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (strand_left ..))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show b+9-1 = (b+8) by omega] using (show core m (a+7,b+9-1) ∈ falling m (a+7) (b+9) from strand_right ..)))))))))))))
  · simp only [add_zero]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega)))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (by simpa only [show a+9-1 = (a+8) by omega] using (show core m (a+9-1,b+6) ∈ falling m (a+9) (b+6) from strand_left ..))))))))))))))))))
  · simp only [add_zero]
    exact Or.inl (Or.inl (Or.inr (pin_core ..)))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (strand_right ..)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega)))))))))))))))))

theorem crossing_houses (hm : 4 ≤ m) (a b : ℤ) (ok : ℤ → ℤ → Prop) :
    houses (crossing m a b ok) ((reads m a b ∪ routes m a b) ∪ demands m a b ok) := by
  simp only [reads,routes,houses_union]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩⟩,?_⟩
  · exact (pin_house m ((a+7),b) (ver m (a+7) b 0)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  · exact (pin_house m ((a+9),b) (ver m (a+9) b 0)).weaken (fun _ h => Or.inl (Or.inl (Or.inr (h))))
  · exact (pin_house m (a,(b+7)) (hor m a (b+7) 0)).weaken (fun _ h => Or.inl (Or.inr (h)))
  · exact (pin_house m (a,(b+9)) (hor m a (b+9) 0)).weaken (fun _ h => Or.inr (h))
  · exact (readRow_houses m a b).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))
  · exact (jumpRow_houses m a b).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))
  · exact (readCol_houses m a b).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  · exact (jumpCol_houses m a b).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  · exact (alongX_houses m (b+1) (a+5) (a+7)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))
  · exact (falling_houses m (a+5) (b+2)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))))
  · exact (alongY_houses m (a+4) (b+2) (b+3)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))))))
  · exact (alongY_houses m (a+1) (b+5) (b+7)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))
  · exact (falling_houses m (a+2) (b+5)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))))
  · exact (alongX_houses m (b+4) (a+2) (a+4)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))))))
  · exact (alongY_houses m (a+9) (b+1) (b+5)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))
  · exact (falling_houses m (a+9) (b+6)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))
  · exact (alongX_houses m (b+6) (a+6) (a+8)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))
  · exact (rising_houses m (a+6) (b+6)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))))))
  · exact (alongY_houses m (a+5) (b+4) (b+5)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))))))))
  · exact (alongX_houses m (b+9) (a+1) (a+6)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))
  · exact (falling_houses m (a+7) (b+9)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))
  · exact (alongY_houses m (a+7) (b+4) (b+8)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))
  · exact (rising_houses m (a+7) (b+4)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))))))))
  · exact (alongX_houses m (b+3) (a+5) (a+6)).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))))))))))
  · exact (glued_houses hm a b ok).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))))))))))))))))))))

end SmallCover.Draft.Mesh
