import SmallCover.Draft.Anchors

/-! Exhaustive incidence classification at a seam or four-block corner.
The quantifier ranges over the entire address set. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
variable {m : ℤ} {B : Finset Addr} {x y : Signal}

def near (m d : ℤ) := -m ≤ d ∧ d ≤ m+1

theorem near_axis (hm : 4 ≤ m) {u i j d : ℤ} (b : -m ≤ u ∧ u ≤ m) (hd : near m d) :
    zone m (j*len m+u) (i*len m+d) ↔
    (j = i-1 ∧ d < u) ∨ (j = i ∧ u ≤ d) := by
  have hs := scale_bounds hm
  have hpos := hs.2.2.le
  unfold near at hd
  unfold zone
  constructor
  · intro h
    have lo : i-1 ≤ j := by
      by_contra! hl
      have hh : j+2 ≤ i := by omega
      linarith [mul_le_mul_of_nonneg_right hh hpos]
    have hi : j ≤ i := by
      by_contra! hl
      have hh : i+1 ≤ j := by omega
      linarith [mul_le_mul_of_nonneg_right hh hpos]
    rcases (show j = i-1 ∨ j = i by omega) with rfl|rfl
    · left; exact ⟨rfl,by linarith⟩
    · right; exact ⟨rfl,by linarith⟩
  · rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> constructor <;> linarith

theorem middle_axis (hm : 4 ≤ m) {u i j : ℤ} (b : -m ≤ u ∧ u ≤ m) :
    zone m (j*len m+u) (i*len m+mid m) ↔ j = i := by
  have h := scale_bounds hm
  have z : zone m (j*len m+u) (j*len m+mid m) := by unfold zone; omega
  exact ⟨same_index hm z,fun e => by rw [← e]; exact z⟩

def hor (m i j d : ℤ) := pt m (i,j) d (mid m)
def ver (m i j d : ℤ) := pt m (i,j) (mid m) d

theorem at_h (hm : 4 ≤ m) (bound : bounded m B x y) (i j : ℤ) {d : ℤ} (hd : near m d) :
    coversAt m B x y (hor m i j d) ↔
    ((i-1,j) ∈ B ∧ d < x (i-1,j)) ∨ ((i,j) ∈ B ∧ x (i,j) ≤ d) := by
  constructor
  · rintro ⟨⟨a,b⟩,ha,h1,h2⟩
    obtain ⟨l,r,w⟩ := bound _ ha
    have e : b = j := (middle_axis hm w).mp h2
    subst b
    rcases (near_axis hm ⟨l,r⟩ hd (i:=i)).mp h1 with ⟨e,h⟩|⟨e,h⟩
    · change a = _ at e
      subst a
      exact Or.inl ⟨ha,h⟩
    · change a = _ at e
      subst a
      exact Or.inr ⟨ha,h⟩
  · rintro (⟨h,t⟩|⟨h,t⟩) <;> obtain ⟨l,r,w⟩ := bound _ h
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hd).mpr (.inl ⟨rfl,t⟩),(middle_axis hm w).mpr rfl⟩
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hd).mpr (.inr ⟨rfl,t⟩),(middle_axis hm w).mpr rfl⟩

theorem at_v (hm : 4 ≤ m) (bound : bounded m B x y) (i j : ℤ) {d : ℤ} (hd : near m d) :
    coversAt m B x y (ver m i j d) ↔
    ((i,j-1) ∈ B ∧ d < y (i,j-1)) ∨ ((i,j) ∈ B ∧ y (i,j) ≤ d) := by
  constructor
  · rintro ⟨⟨a,b⟩,ha,h1,h2⟩
    obtain ⟨l,r,w⟩ := bound _ ha
    have e : a = i := (middle_axis hm ⟨l,r⟩).mp h1
    subst a
    rcases (near_axis hm w hd (i:=j)).mp h2 with ⟨e,h⟩|⟨e,h⟩
    · change b = _ at e
      subst b
      exact Or.inl ⟨ha,h⟩
    · change b = _ at e
      subst b
      exact Or.inr ⟨ha,h⟩
  · rintro (⟨h,t⟩|⟨h,t⟩) <;> obtain ⟨l,r,w⟩ := bound _ h
    · exact ⟨_,h,(middle_axis hm ⟨l,r⟩).mpr rfl,(near_axis hm w hd).mpr (.inl ⟨rfl,t⟩)⟩
    · exact ⟨_,h,(middle_axis hm ⟨l,r⟩).mpr rfl,(near_axis hm w hd).mpr (.inr ⟨rfl,t⟩)⟩

def four (B : Finset Addr) (x y : Signal) (i j s t : ℤ) :=
  ((i-1,j-1) ∈ B ∧ s < x (i-1,j-1) ∧ t < y (i-1,j-1)) ∨
  ((i,j-1) ∈ B ∧ x (i,j-1) ≤ s ∧ t < y (i,j-1)) ∨
  ((i-1,j) ∈ B ∧ s < x (i-1,j) ∧ y (i-1,j) ≤ t) ∨
  ((i,j) ∈ B ∧ x (i,j) ≤ s ∧ y (i,j) ≤ t)

theorem at_corner (hm : 4 ≤ m) (bound : bounded m B x y) (i j : ℤ)
    {s t : ℤ} (hs : near m s) (ht : near m t) :
    coversAt m B x y (pt m (i,j) s t) ↔ four B x y i j s t := by
  constructor
  · rintro ⟨⟨a,b⟩,ha,h1,h2⟩
    obtain ⟨l,r,w⟩ := bound _ ha
    have p := (near_axis hm ⟨l,r⟩ hs (i:=i) (j:=a)).mp h1
    have q := (near_axis hm w ht (i:=j) (j:=b)).mp h2
    rcases p with ⟨rfl,p⟩|⟨rfl,p⟩ <;> rcases q with ⟨rfl,q⟩|⟨rfl,q⟩
    · exact .inl ⟨ha,p,q⟩
    · exact .inr (.inr (.inl ⟨ha,p,q⟩))
    · exact .inr (.inl ⟨ha,p,q⟩)
    · exact .inr (.inr (.inr ⟨ha,p,q⟩))
  · rintro (⟨h,p,q⟩|⟨h,p,q⟩|⟨h,p,q⟩|⟨h,p,q⟩) <;> obtain ⟨l,r,w⟩ := bound _ h
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hs).mpr (.inl ⟨rfl,p⟩),(near_axis hm w ht).mpr (.inl ⟨rfl,q⟩)⟩
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hs).mpr (.inr ⟨rfl,p⟩),(near_axis hm w ht).mpr (.inl ⟨rfl,q⟩)⟩
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hs).mpr (.inl ⟨rfl,p⟩),(near_axis hm w ht).mpr (.inr ⟨rfl,q⟩)⟩
    · exact ⟨_,h,(near_axis hm ⟨l,r⟩ hs).mpr (.inr ⟨rfl,p⟩),(near_axis hm w ht).mpr (.inr ⟨rfl,q⟩)⟩
end SmallCover.Draft.Mesh
