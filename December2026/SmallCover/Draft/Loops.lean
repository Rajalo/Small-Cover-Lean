import SmallCover.Draft.Wires

/-! Full rectangular loops in an arbitrary larger block set. Corner
vacancies are the only restrictions on the remaining addresses. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
variable {m l r b t : ℤ} {B : Finset Addr} {x y : Signal}

def loopPts (m l r b t : ℤ) (col : Bool) : Set Addr :=
  hRun m t (l+1) (r-1) ∪ hRun m b (l+1) (r-1) ∪
  vRun m l (b+1) (t-1) ∪ vRun m r (b+1) (t-1) ∪
  up m (l+1) t ∪ down m r t ∪ down m (l+1) (b+1) ∪ up m r (b+1) ∪
  {if col then ver m r t 0 else hor m r t 0}

structure Frame (B : Finset Addr) (l r b t : ℤ) : Prop where
  wide : l+2 ≤ r
  tall : b+2 ≤ t
  top : H B t (l+1) (r-1)
  bot : H B b (l+1) (r-1)
  left : V B l (b+1) (t-1)
  right : V B r (b+1) (t-1)
  tl : Up B (l+1) t
  tr : Down B r t
  bl : Down B (l+1) (b+1)
  br : Up B r (b+1)

/-- The two directed offsets on a long run are trapped by the return
path, so the value is constant even at crossings of two loops. -/
theorem loop_sound (hm : 4 ≤ m) (h : bounded m B x y) (s : Frame B l r b t)
    {col : Bool} (cov : Served m B x y (loopPts m l r b t col)) :
    ∃ p : ℤ, 1 ≤ p ∧ p ≤ m ∧
      (∀ i, l < i → i < r → x (i,t) = if col then -p else p) ∧
      (∀ j, b < j → j < t → y (r,j) = if col then p else -p) := by
  simp only [loopPts, union_iff, single_iff] at cov
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨top,bot⟩,left⟩,right⟩,tl⟩,tr⟩,bl⟩,br⟩,bd⟩ := cov
  have hw := s.wide
  have hh := s.tall
  have T := (horizontal hm h s.top).mp top
  have R := (vertical hm h s.right).mp right
  have t0 := T _ _ le_rfl (by omega) le_rfl
  have r0 := R _ _ le_rfl (by omega) le_rfl
  have b0 := (horizontal hm h s.bot).mp bot _ _ le_rfl (by omega) le_rfl
  have l0 := (vertical hm h s.left).mp left _ _ le_rfl (by omega) le_rfl
  have h1 := (rise_iff hm h s.tl).mp tl
  have h2 := (fall_iff hm h s.tr).mp tr
  have h3 := (fall_iff hm h s.bl).mp bl
  have h4 := (rise_iff hm h s.br).mp br
  simp only [add_sub_cancel_right,max_le_iff,le_min_iff] at h1 h2 h3 h4
  have eq : x (r-1,t) = -y (r,t-1) ∧ x (l+1,t) = x (r-1,t) ∧ y (r,b+1) = y (r,t-1) := by
    omega
  have tx (i) (a : l < i) (c : i < r) : x (i,t) = x (r-1,t) :=
    le_antisymm ((T _ i le_rfl (by omega) (by omega)).trans_eq eq.2.1)
      (T i _ (by omega) (by omega) le_rfl)
  have ry (j) (a : b < j) (c : j < t) : y (r,j) = y (r,t-1) :=
    le_antisymm ((R _ j le_rfl (by omega) (by omega)).trans_eq eq.2.2)
      (R j _ (by omega) (by omega) le_rfl)
  have he := s.tr.2.2.2
  cases col with
  | false =>
    have hp := (at_h hm h r t (d:=0) (by unfold near; omega)).mp bd
    have pos := (hp.resolve_right (fun a => he a.1)).2
    exact ⟨x (r-1,t),by omega,(h _ s.tr.1).2.1,tx,fun j a c =>
      (ry j a c).trans (by simp [eq.1])⟩
  | true =>
    have hp := (at_v hm h r t (d:=0) (by unfold near; omega)).mp bd
    have pos := (hp.resolve_right (fun a => he a.1)).2
    exact ⟨y (r,t-1),by omega,(h _ s.tr.2.1).2.2.2,fun i a c =>
      (tx i a c).trans eq.1,ry⟩

/-- Horizontal and vertical runs constrain only their own coordinate
except at the two endpoints of a bend. -/
structure Paint (x y : Signal) (l r b t p : ℤ) : Prop where
  top : ∀ i, l+1 ≤ i → i ≤ r-1 → x (i,t) = p
  bot : ∀ i, l+1 ≤ i → i ≤ r-1 → x (i,b) = -p
  left : ∀ j, b+1 ≤ j → j ≤ t-1 → y (l,j) = p
  right : ∀ j, b+1 ≤ j → j ≤ t-1 → y (r,j) = -p
  extra : y (l+1,t) = p ∧ y (r-1,t) = -p ∧ y (l+1,b) = p ∧ y (r-1,b) = -p ∧
    x (l,t-1) = p ∧ x (l,b+1) = -p ∧ x (r,t-1) = p ∧ x (r,b+1) = -p

theorem loop_complete (hm : 4 ≤ m) (h : bounded m B x y) (s : Frame B l r b t)
    {col : Bool} {p : ℤ} (pos : if col then p < 0 else 0 < p)
    (f : Paint x y l r b t p) : Served m B x y (loopPts m l r b t col) := by
  have hw := s.wide
  have hh := s.tall
  simp only [loopPts,union_iff,single_iff]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨(horizontal hm h s.top).mpr ?_,(horizontal hm h s.bot).mpr ?_⟩,
    (vertical hm h s.left).mpr ?_⟩,(vertical hm h s.right).mpr ?_⟩,
    (rise_iff hm h s.tl).mpr ?_⟩,(fall_iff hm h s.tr).mpr ?_⟩,
    (fall_iff hm h s.bl).mpr ?_⟩,(rise_iff hm h s.br).mpr ?_⟩,?_⟩
  · intro a c ha hac hc; rw [f.top c (by omega) hc,f.top a ha (by omega)]
  · intro a c ha hac hc; rw [f.bot c (by omega) hc,f.bot a ha (by omega)]
  · intro a c ha hac hc; rw [f.left c (by omega) hc,f.left a ha (by omega)]
  · intro a c ha hac hc; rw [f.right c (by omega) hc,f.right a ha (by omega)]
  · have := f.extra
    rw [add_sub_cancel_right,f.top _ le_rfl (by omega),f.left _ (by omega) le_rfl]
    omega
  · have := f.extra
    rw [f.top _ (by omega) le_rfl,f.right _ (by omega) le_rfl]
    omega
  · have := f.extra
    simp only [add_sub_cancel_right,f.bot _ le_rfl (by omega),f.left _ le_rfl (by omega)]
    omega
  · have := f.extra
    rw [add_sub_cancel_right,f.bot _ (by omega) le_rfl,f.right _ le_rfl (by omega)]
    omega
  · cases col with
    | false =>
      exact (at_h hm h r t (d:=0) (by unfold near; omega)).mpr
        (.inl ⟨s.tr.1,by rw [f.top _ (by omega) le_rfl]; exact pos⟩)
    | true =>
      simp at pos
      exact (at_v hm h r t (d:=0) (by unfold near; omega)).mpr
        (.inl ⟨s.tr.2.1,by rw [f.right _ (by omega) le_rfl]; omega⟩)
end SmallCover.Draft.Mesh
