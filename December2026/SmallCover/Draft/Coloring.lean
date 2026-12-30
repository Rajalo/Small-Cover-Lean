import SmallCover.Draft.Grid

/-! Consistency of all offset prescriptions. Away from the crossings
each coordinate depends on a single axis. In a crossing we override the
two coordinates together, keeping the values on the main runs. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
set_option maxHeartbeats 1200000
variable {k : ℕ} {m : ℤ} {p : Fin k → ℤ}

/-- 'dual' selects the vertical signal. The second level in each
pair supplies the transverse offset at a bend. -/
def stripe (dual : Bool) (p : Fin k → ℤ) (i : Fin k) (d z : ℤ) :=
  (o i-1 ≤ d ∧ d ≤ o i ∧ z = p i) ∨
  (-o i ≤ d ∧ d ≤ -o i+1 ∧ z = (if dual then p i else -p i)) ∨
  (-o i-20 ≤ d ∧ d ≤ -o i-19 ∧ z = (if dual then -p i else p i)) ∨
  (span k+o i+(if dual then 0 else 20)-1 ≤ d ∧
    d ≤ span k+o i+(if dual then 0 else 20) ∧ z = -p i)

theorem consistent (dual : Bool) (i j : Fin k) {d z w : ℤ}
    (g : stripe dual p i d z) (h : stripe dual p j d w) : z = w := by
  by_cases e : i = j
  · subst j
    cases dual <;> simp [stripe, o, span] at g h <;> omega
  · have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
    cases dual <;> simp [stripe, o, span] at g h <;> omega

theorem base_signals (dual : Bool) (hm : 4 ≤ m) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ m) :
    ∃ f : ℤ → ℤ, (∀ d, -m ≤ f d ∧ f d ≤ m) ∧
      ∀ i d z, stripe dual p i d z → f d = z := by
  have chooseLevel (d : ℤ) : ∃ u : ℤ, (-m ≤ u ∧ u ≤ m) ∧
      ∀ i z, stripe dual p i d z → u = z := by
    by_cases h : ∃ i z, stripe dual p i d z
    · obtain ⟨i,z,g⟩ := h
      refine ⟨z,?_,fun j w h => consistent dual i j g h⟩
      have := hp i
      cases dual <;> simp [stripe] at g <;> omega
    · exact ⟨0,by omega,fun i z g => False.elim (h ⟨i,z,g⟩)⟩
  choose f bf hf using chooseLevel
  exact ⟨f,bf,fun i d z g => hf d i z g⟩

def atPatch (i j : Fin k) (v : Addr) := (v.1-o j,v.2-o i) ∈ pattern

theorem single_patch {i j r t : Fin k} {v : Addr} (h : atPatch i j v) (g : atPatch r t v) :
    i = r ∧ j = t := by
  have a := patch_bounds _ h
  have b := patch_bounds _ g
  dsimp only at a b
  exact ⟨(unique_origin i r (u:=v.2-o i) (v:=v.2-o r) (by omega) (by omega) (by omega)).1,
    (unique_origin j t (u:=v.1-o j) (v:=v.1-o t) (by omega) (by omega) (by omega)).1⟩

theorem match_main (dual : Bool) (i j : Fin k) {d z : ℤ}
    (h : stripe dual p i d z) (a : 0 ≤ d-o j) (b : d-o j ≤ 9) :
    d-o j = 0 ∧ z = p j := by
  by_cases e : i = j
  · subst j
    cases dual <;> simp [stripe, o, span] at h <;> unfold o at * <;> omega
  · have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
    cases dual <;> simp [stripe, o, span] at h <;> unfold o at * <;> omega

def compatible (p : Fin k → ℤ) (m : ℤ) (v : Addr) (u w : ℤ) :=
  (-m ≤ u ∧ u ≤ m ∧ -m ≤ w ∧ w ≤ m) ∧
  (∀ i z, stripe false p i v.2 z → u = z) ∧
  (∀ i z, stripe true p i v.1 z → w = z) ∧
  ∀ i j, atPatch i j v →
    u = xLocal m (p i) (p j) (v.1-o j) (v.2-o i) ∧ w = yLocal m (p i) (p j) (v.1-o j) (v.2-o i)

theorem color_vertex (hm : 4 ≤ m) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ m) (v : Addr) :
    ∃ u w, compatible p m v u w := by
  by_cases c : ∃ i j : Fin k, atPatch i j v
  · obtain ⟨i,j,g⟩ := c
    have h := patch_bounds _ g
    dsimp only at h
    have t := tint_bounds hm (hp i) (hp j) (v.1-o j) (v.2-o i)
    refine ⟨_,_,⟨t.1.1,t.1.2,t.2⟩,?_,?_,?_⟩
    · intro n z hz
      obtain ⟨e,rfl⟩ := match_main false n i hz h.2.2.1 h.2.2.2
      rw [xLocal, if_pos e]
    · intro n z hz
      obtain ⟨e,rfl⟩ := match_main true n j hz h.1 h.2.1
      rw [yLocal, if_pos e]
    · intro n t ht
      obtain ⟨rfl,rfl⟩ := single_patch g ht
      exact ⟨rfl,rfl⟩
  · obtain ⟨x,bx,hx⟩ := base_signals false hm hp
    obtain ⟨y,by',hy⟩ := base_signals true hm hp
    exact ⟨x v.2,y v.1,⟨(bx _).1,(bx _).2,by' _⟩,fun i z => hx i _ z,
      fun i z => hy i _ z,fun i j h => False.elim (c ⟨i,j,h⟩)⟩

theorem coloring (hm : 4 ≤ m) (hp : ∀ i, 1 ≤ p i ∧ p i ≤ m) :
    ∃ x y : Signal, bounded m (blocks k) x y ∧
      (∀ i, Paint x y (-o i) (span k+o i) (-o i) (o i) (p i)) ∧
      (∀ j, Paint x y (-o j-20) (o j) (-o j-20) (span k+o j+20) (-p j)) ∧
      ∀ i j, tinted x y (o j) (o i) m (p i) (p j) := by
  choose x y h using color_vertex hm hp
  have X (i : Fin k) (u v z) (g : stripe false p i v z) : x (u,v) = z :=
    (h _).2.1 i z g
  have Y (i : Fin k) (u v z) (g : stripe true p i u z) : y (u,v) = z :=
    (h _).2.2.1 i z g
  refine ⟨x,y,fun v _ => (h v).1,?_,?_,?_⟩
  · intro i
    refine ⟨fun _ _ _ => X i _ _ _ ?_,fun _ _ _ => X i _ _ _ ?_,
      fun _ _ _ => Y i _ _ _ ?_,fun _ _ _ => Y i _ _ _ ?_,Y i _ _ _ ?_,Y i _ _ _ ?_,
      Y i _ _ _ ?_,Y i _ _ _ ?_,X i _ _ _ ?_,X i _ _ _ ?_,X i _ _ _ ?_,X i _ _ _ ?_⟩ <;>
      simp [stripe]
  · intro j
    refine ⟨fun _ _ _ => X j _ _ _ ?_,fun _ _ _ => X j _ _ _ ?_,
      fun _ _ _ => Y j _ _ _ ?_,fun _ _ _ => Y j _ _ _ ?_,Y j _ _ _ ?_,Y j _ _ _ ?_,
      Y j _ _ _ ?_,Y j _ _ _ ?_,X j _ _ _ ?_,X j _ _ _ ?_,X j _ _ _ ?_,X j _ _ _ ?_⟩ <;>
      simp [stripe] <;> omega
  · intro i j u v g
    have w : atPatch i j (o j+u,o i+v) := by simpa [atPatch]
    simpa only [add_sub_cancel_left] using (h _).2.2.2 i j w
end SmallCover.Draft.Mesh
