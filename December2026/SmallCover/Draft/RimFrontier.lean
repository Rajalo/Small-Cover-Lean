import SmallCover.Draft.RimDirections

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

variable {u v w : Addr} {g : ℤ → ℤ → Bool}

/-! The straight edges between successive lattice points trace exactly
the frontier, also at reflex corners and on collinear runs. -/

def side (u v : Addr) : Set Plane :=
  uIcc (u.1:ℝ) v.1 ×ˢ uIcc (u.2:ℝ) v.2

theorem side_symm (u v : Addr) : side u v = side v u := by
  unfold side
  rw [uIcc_comm (u.1:ℝ),uIcc_comm (u.2:ℝ)]

theorem side_left (u v : Addr) : realPt u ∈ side u v :=
  ⟨left_mem_uIcc,left_mem_uIcc⟩

theorem side_right (u v : Addr) : realPt v ∈ side u v :=
  ⟨right_mem_uIcc,right_mem_uIcc⟩

theorem east (i j : ℤ) : side (i,j) (i+1,j) = band i ×ˢ {(j:ℝ)} := by
  simp [side,band,uIcc_of_le]

theorem north (i j : ℤ) : side (i,j) (i,j+1) = {(i:ℝ)} ×ˢ band j := by
  simp [side,band,uIcc_of_le]

def changeX (g : ℤ → ℤ → Bool) (i j : ℤ) := g i j ≠ g (i-1) j
def changeY (g : ℤ → ℤ → Bool) (i j : ℤ) := g i j ≠ g i (j-1)
def runs (g : ℤ → ℤ → Bool) (p : Plane) := ∃ u v, arc g u v ∧ p ∈ side u v

theorem vertical (h : changeX g i j) (x : p.1 = i) (y : p.2 ∈ band j) : runs g p := by
  have m : p ∈ side (i,j) (i,j+1) := by rw [north]; exact ⟨x,y⟩
  unfold changeX at h
  cases a : g i j <;> cases b : g (i-1) j <;> simp [a,b] at h
  · exact ⟨_,_,steps.mpr (.inr (.inl ⟨b,a,rfl⟩)),m⟩
  · rw [side_symm] at m
    exact ⟨_,_,steps.mpr (.inr (.inr (.inr ⟨by simp [a],by simp [b],by simp⟩))),m⟩

theorem horizontal (h : changeY g i j) (x : p.1 ∈ band i) (y : p.2 = j) : runs g p := by
  have m : p ∈ side (i,j) (i+1,j) := by rw [east]; exact ⟨x,y⟩
  unfold changeY at h
  cases a : g i j <;> cases b : g i (j-1) <;> simp [a,b] at h
  · rw [side_symm] at m
    exact ⟨_,_,steps.mpr (.inr (.inr (.inl ⟨by simp [b],by simp [a],by simp⟩))),m⟩
  · exact ⟨_,_,steps.mpr (.inl ⟨a,b,rfl⟩),m⟩

theorem adjacent {x : ℝ} (a : x ∈ band i) (b : x ∈ band j) (lt : i < j) :
    i = j-1 ∧ x = j := by
  have h : (j:ℝ) ≤ i+1 := b.1.trans a.2
  have le : j ≤ i+1 := by exact_mod_cast h
  have t : (i:ℝ)+1 = j := by exact_mod_cast (show i+1 = j by omega)
  exact ⟨by omega,le_antisymm (a.2.trans_eq t) b.1⟩

theorem on_trace (pos : positive (entries F)) (h : p ∈ frontier (region F)) :
    runs (filled F) p := by
  obtain ⟨i,j,a,b,x,y,u,v,on,off⟩ := (transition pos).mp h
  cases c : filled F a j
  · rcases lt_trichotomy a i with l|rfl|l
    · obtain ⟨e,f⟩ := adjacent u x l
      exact vertical (i:=i) (j:=j) (by unfold changeX; rw [← e,on,c]; decide) f y
    · simp [on] at c
    · obtain ⟨e,f⟩ := adjacent x u l
      exact vertical (i:=a) (j:=j) (by unfold changeX; rw [← e,on,c]; decide) f y
  · rcases lt_trichotomy b j with l|rfl|l
    · obtain ⟨e,f⟩ := adjacent v y l
      exact horizontal (i:=a) (j:=j) (by unfold changeY; rw [← e,c,off]; decide) u f
    · simp [c] at off
    · obtain ⟨e,f⟩ := adjacent y v l
      exact horizontal (i:=a) (j:=b) (by unfold changeY; rw [← e,c,off]; decide) u f

theorem on_rim (pos : positive (entries F)) (h : arc (filled F) u v) :
    side u v ⊆ frontier (region F) := by
  rcases u with ⟨x,y⟩
  intro p hp
  apply (transition pos).mpr
  rcases steps.mp h with ⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩|⟨a,b,rfl⟩
  · rw [east] at hp
    have e : p.2 = y := hp.2
    exact ⟨x,y,x,y-1,hp.1,e.symm ▸ band_left _,hp.1,e.symm ▸ band_right _,a,b⟩
  · rw [north] at hp
    have e : p.1 = x := hp.1
    exact ⟨x-1,y,x,y,e.symm ▸ band_right _,hp.2,e.symm ▸ band_left _,hp.2,a,b⟩
  · have s := east (x-1) y
    rw [sub_add_cancel] at s
    rw [side_symm,s] at hp
    have e : p.2 = y := hp.2
    exact ⟨x-1,y-1,x-1,y,hp.1,e.symm ▸ band_right _,hp.1,e.symm ▸ band_left _,a,b⟩
  · have s := north x (y-1)
    rw [sub_add_cancel] at s
    rw [side_symm,s] at hp
    have e : p.1 = x := hp.1
    exact ⟨x,y-1,x-1,y-1,e.symm ▸ band_left _,hp.2,e.symm ▸ band_right _,hp.2,a,b⟩

theorem exact_rim (pos : positive (entries F)) :
    p ∈ frontier (region F) ↔ runs (filled F) p :=
  ⟨on_trace pos,fun ⟨_,_,h,m⟩ => on_rim pos h m⟩

end SmallCover.Draft.Mesh.Rim
