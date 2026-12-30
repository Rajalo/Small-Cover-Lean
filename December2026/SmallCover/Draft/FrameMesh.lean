import SmallCover.Draft.RunMesh

/-! A connected frame, its closing boundary point, and all cores on
the four runs. The same construction handles the transposed column. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1400000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

variable {l r b t : ℤ}

def gate (m r t : ℤ) (col : Bool) :=
  if col then pin m (r,t-1) (ver m r t 0) else pin m (r-1,t) (hor m r t 0)

def frameMesh (m l r b t : ℤ) (col : Bool) :=
  alongX m t (l+1) (r-1) ∪ rising m (l+1) t ∪ alongY m l (b+1) (t-1) ∪
  falling m (l+1) (b+1) ∪ alongX m b (l+1) (r-1) ∪ rising m r (b+1) ∪
  alongY m r (b+1) (t-1) ∪ falling m r t ∪ gate m r t col

theorem gate_net {col : Bool} (s : Down B r t)
    (c : required P {if col then ver m r t 0 else hor m r t 0}) :
    Net P (gate m r t col) := by
  have big := P.big
  have scale := scale_bounds big
  cases col with
  | false =>
    apply pin_net s.1
    intro x y h
    have A := P.bound h _ s.1
    have g := (at_h big (P.bound h) r t (d:=0) (by unfold near; omega)).mp (single_iff.mp (c h))
    have pos := (g.resolve_right (fun z => s.2.2.2 z.1)).2
    simp only [fitsTile, withinBox, tile, hor, pt, footprint,place,sub_mul,one_mul]
    omega
  | true =>
    apply pin_net s.2.1
    intro x y h
    have A := P.bound h _ s.2.1
    have g := (at_v big (P.bound h) r t (d:=0) (by unfold near; omega)).mp (single_iff.mp (c h))
    have pos := (g.resolve_right (fun z => s.2.2.2 z.1)).2
    simp only [fitsTile, withinBox, tile, ver, pt, footprint,place,sub_mul,one_mul]
    omega

theorem frame_net {col : Bool} (s : Frame B l r b t)
    (c : required P (loopPts m l r b t col)) : Net P (frameMesh m l r b t col) := by
  have w := s.wide
  have h := s.tall
  simp only [loopPts,req_union] at c
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨top,bot⟩,left⟩,right⟩,tl⟩,tr⟩,bl⟩,br⟩,bd⟩ := c
  have n0 := alongX_net (by omega) s.top top
  have n1 := n0.join (a:=(l+1,t)) (rising_net s.tl tl)
    (alongX_core _ _ le_rfl (by omega)) (strand_right ..)
  have n2 := n1.join (a:=(l,t-1)) (alongY_net (by omega) s.left left)
    (.inr (by simpa only [add_sub_cancel_right] using
      (show core m (l+1-1,t-1) ∈ rising m (l+1) t from strand_left ..)))
    (alongY_core _ _ (by omega) le_rfl)
  have n3 := n2.join (a:=(l,b+1)) (falling_net s.bl bl)
    (.inr (alongY_core _ _ le_rfl (by omega))) (by
      simpa only [add_sub_cancel_right] using
        (show core m (l+1-1,b+1) ∈ falling m (l+1) (b+1) from strand_left ..))
  have n4 := n3.join (a:=(l+1,b)) (alongX_net (by omega) s.bot bot)
    (.inr (by simpa only [add_sub_cancel_right] using
      (show core m (l+1,b+1-1) ∈ falling m (l+1) (b+1) from strand_right ..)))
    (alongX_core _ _ le_rfl (by omega))
  have n5 := n4.join (a:=(r-1,b)) (rising_net s.br br)
    (.inr (alongX_core _ _ (by omega) le_rfl)) (by
      simpa only [add_sub_cancel_right] using
        (show core m (r-1,b+1-1) ∈ rising m r (b+1) from strand_left ..))
  have n6 := n5.join (a:=(r,b+1)) (alongY_net (by omega) s.right right)
    (.inr (strand_right ..)) (alongY_core _ _ le_rfl (by omega))
  have n7 := n6.join (a:=(r,t-1)) (falling_net s.tr tr)
    (.inr (alongY_core _ _ (by omega) le_rfl)) (strand_right ..)
  have g := gate_net (col:=col) s.tr bd
  cases col
  · exact n7.join (a:=(r-1,t)) g (.inr (strand_left ..)) (pin_core ..)
  · exact n7.join (a:=(r,t-1)) g (.inr (strand_right ..)) (pin_core ..)

theorem frame_core (m : ℤ) (c : Bool) {i j : ℤ} (h : rail l r b t i j) :
    core m (i,j) ∈ frameMesh m l r b t c := by
  rcases h with ⟨il,ir,rfl|rfl⟩|⟨jb,jt,rfl|rfl⟩
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongX_core _ _ (by omega) (by omega))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (alongX_core _ _ (by omega) (by omega)))))))))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))))))
  · exact Or.inl (Or.inl (Or.inr (alongY_core _ _ (by omega) (by omega))))

theorem gate_houses (m r t : ℤ) (col : Bool) :
    houses (gate m r t col) {if col then ver m r t 0 else hor m r t 0} := by
  cases col <;> exact pin_house _ _ _

theorem frame_houses (m l r b t : ℤ) (c : Bool) :
    houses (frameMesh m l r b t c) (loopPts m l r b t c) := by
  simp only [loopPts,houses_union]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · exact (alongX_houses _ _ _ _).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h)))))))))
  · exact (alongX_houses _ _ _ _).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))
  · exact (alongY_houses _ _ _ _).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h))))))))
  · exact (alongY_houses _ _ _ _).weaken (fun _ h => Or.inl (Or.inl (Or.inr (h))))
  · exact (rising_houses _ _ _ ).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))))
  · exact (falling_houses _ _ _ ).weaken (fun _ h => Or.inl (Or.inr (h)))
  · exact (falling_houses _ _ _ ).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (h)))))))
  · exact (rising_houses _ _ _ ).weaken (fun _ h => Or.inl (Or.inl (Or.inl (Or.inr (h)))))
  · exact (gate_houses _ _ _ _).weaken (fun _ h => Or.inr (h))

end SmallCover.Draft.Mesh
