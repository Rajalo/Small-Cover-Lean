import SmallCover.Draft.RimGrid

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {u v w : Addr} {g : ℤ → ℤ → Bool}

/-! Two different oriented sides can meet only at a shared endpoint.
The proof uses floor and ceiling in both coordinates, so it covers
collinear sides and transverse intersections in one test. -/

def lo (p : Plane) : Addr := (⌊p.1⌋,⌊p.2⌋)
def hi (p : Plane) : Addr := (⌈p.1⌉,⌈p.2⌉)

def profile (p : Plane) (u v : Addr) :=
  (p = realPt u ∨ p = realPt v) ∨
  ((lo p = u ∧ hi p = v) ∨ (lo p = v ∧ hi p = u))

theorem profile.swap (a : profile p u v) : profile p v u := by
  unfold profile at *
  tauto

theorem middle {x : ℝ} (a : x ∈ band i) :
    x = i ∨ x = ((i+1:ℤ):ℝ) ∨ ⌊x⌋ = i ∧ ⌈x⌉ = i+1 := by
  rw [Int.cast_add,Int.cast_one]
  rcases a.1.eq_or_lt with h|h
  · exact .inl h.symm
  rcases a.2.eq_or_lt with e|e
  · exact .inr (.inl e)
  exact .inr (.inr ⟨Int.floor_eq_iff.mpr ⟨h.le,e⟩,Int.ceil_eq_iff.mpr
    (by push_cast; exact ⟨by linarith,e.le⟩)⟩)

theorem profile_east (m : p ∈ side (i,j) (i+1,j)) : profile p (i,j) (i+1,j) := by
  rw [east] at m
  have e : p.2 = j := m.2
  rcases middle m.1 with h|h|⟨a,b⟩
  · exact .inl (.inl (Prod.ext h e))
  · exact .inl (.inr (Prod.ext h e))
  · exact .inr (.inl (by simp [lo,hi,a,b,e]))

theorem profile_north (m : p ∈ side (i,j) (i,j+1)) : profile p (i,j) (i,j+1) := by
  rw [north] at m
  have e : p.1 = i := m.1
  rcases middle m.2 with h|h|⟨a,b⟩
  · exact .inl (.inl (Prod.ext e h))
  · exact .inl (.inr (Prod.ext e h))
  · exact .inr (.inl (by simp [lo,hi,a,b,e]))

theorem classify (h : arc g u v) (m : p ∈ side u v) : profile p u v := by
  rcases u with ⟨x,y⟩
  rcases steps.mp h with ⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · exact profile_east m
  · exact profile_north m
  · rw [side_symm] at m
    have a := @profile_east (x-1) y p
    rw [sub_add_cancel] at a
    exact (a m).swap
  · rw [side_symm] at m
    have a := @profile_north x (y-1) p
    rw [sub_add_cancel] at a
    exact (a m).swap

theorem apart (h : arc g u v) : u ≠ v := by
  rintro rfl
  rcases u with ⟨x,y⟩
  simp [steps] at h
  omega

theorem irreversible (h : arc g u v) : ¬arc g v u := by
  intro d
  have q := flip d
  rcases u with ⟨x,y⟩
  rcases steps.mp h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩ <;>
    simp [steps,reverse,a,b] at q <;> omega

theorem endpoint (a : arc g u v) (m : realPt w ∈ side u v) : w = u ∨ w = v := by
  have t := classify a m
  have inj : Function.Injective realPt := by
    rintro ⟨x,y⟩ ⟨z,w⟩
    simp [realPt]
  rcases t with (b|b)|(⟨b,_⟩|⟨b,_⟩)
  · exact .inl (inj b)
  · exact .inr (inj b)
  · exact .inl (by simpa [lo,realPt] using b)
  · exact .inr (by simpa [lo,realPt] using b)

theorem meeting {z : Addr} (h : arc g u v) (k : arc g w z)
    (ne : u ≠ w) (x : p ∈ side u v) (y : p ∈ side w z) :
    (p = realPt u ∨ p = realPt v) ∧ (p = realPt w ∨ p = realPt z) := by
  have from_left (a : p = realPt u ∨ p = realPt v) : p = realPt w ∨ p = realPt z := by
    rcases a with rfl|rfl <;> exact (endpoint k y).imp (congrArg _) (congrArg _)
  have from_right (a : p = realPt w ∨ p = realPt z) : p = realPt u ∨ p = realPt v := by
    rcases a with rfl|rfl <;> exact (endpoint h x).imp (congrArg _) (congrArg _)
  rcases classify h x with a|a
  · exact ⟨a,from_left a⟩
  rcases classify k y with b|b
  · exact ⟨from_right b,b⟩
  have r : ¬(v = w ∧ u = z) := by
    rintro ⟨rfl,rfl⟩
    exact irreversible h k
  rcases a with ⟨c,d⟩|⟨c,d⟩ <;> rcases b with ⟨e,f⟩|⟨e,f⟩
  · exact (ne (c.symm.trans e)).elim
  · exact (r ⟨d.symm.trans f,c.symm.trans e⟩).elim
  · exact (r ⟨c.symm.trans e,d.symm.trans f⟩).elim
  · exact (ne (d.symm.trans f)).elim

end SmallCover.Draft.Mesh.Rim



