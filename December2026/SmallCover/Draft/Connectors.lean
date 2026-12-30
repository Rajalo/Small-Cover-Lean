import SmallCover.Draft.Strand

/-! Straight and reflected connectors. The paths and attachment vertices
do not depend on the positions chosen by a cover. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1400000
variable {m : ℤ} {B : Finset Addr} {P : Policy m B}

variable {i j : ℤ}
def required (P : Policy m B) (X : Set Addr) :=
  ∀ ⦃x y⦄, P.accepts x y → Served m B x y X

theorem req_union {X Y : Set Addr} : required P (X ∪ Y) ↔ required P X ∧ required P Y :=
  ⟨fun h => ⟨fun _ _ g => (union_iff.mp (h g)).1,fun _ _ g => (union_iff.mp (h g)).2⟩,
   fun h _ _ g => union_iff.mpr ⟨h.1 g,h.2 g⟩⟩

theorem has_tile {S : Set Rect} {z : Addr} (h : tile z ∈ S) : box (tile z) ⊆ material S :=
  fun _ g => mem_iUnion₂.mpr ⟨_,h,g⟩

def east (m i j : ℤ) := strand m (i-1,j) (i,j) (-m) m
  (hor m i j) (hor m i j)

theorem east_net (ha : (i-1,j) ∈ B) (hb : (i,j) ∈ B)
    (rule : ∀ ⦃x y⦄, P.accepts x y → x (i,j) ≤ x (i-1,j)) : Net P (east m i j) := by
  have big := P.big
  have scale := scale_bounds big
  unfold east
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox, tile, hor, pt]
    omega
  intro x y h
  have A := P.bound h _ ha
  have C := P.bound h _ hb
  have cut := rule h
  refine ⟨x (i-1,j),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint, fitsTile, withinBox, footprint, place, tile, hor, pt, sub_mul, one_mul]
    omega

def north (m i j : ℤ) := strand m (i,j-1) (i,j) (-m) m
  (ver m i j) (ver m i j)

theorem north_net (ha : (i,j-1) ∈ B) (hb : (i,j) ∈ B)
    (rule : ∀ ⦃x y⦄, P.accepts x y → y (i,j) ≤ y (i,j-1)) : Net P (north m i j) := by
  have big := P.big
  have scale := scale_bounds big
  unfold north
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox, tile, ver, pt]
    omega
  intro x y h
  have A := P.bound h _ ha
  have C := P.bound h _ hb
  have cut := rule h
  refine ⟨y (i,j-1),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint, fitsTile, withinBox, footprint, place, tile, ver, pt, sub_mul, one_mul]
    omega

def rising (m i j : ℤ) := strand m (i-1,j-1) (i,j) (-m) m
  (fun d => pt m (i,j) d d) (fun d => pt m (i,j) d d)

theorem rising_net (slot : Up B i j) (cov : required P (up m i j)) : Net P (rising m i j) := by
  have ha := slot.1
  have hb := slot.2.1
  have big := P.big
  have scale := scale_bounds big
  unfold rising
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox, tile, pt]
    omega
  intro x y h
  have A := P.bound h _ ha
  have C := P.bound h _ hb
  have cut := (rise_iff P.big (P.bound h) slot).mp (cov h)
  simp only [max_le_iff, le_min_iff] at cut
  refine ⟨min (x (i-1,j-1)) (y (i-1,j-1)),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint, fitsTile, withinBox, footprint, place, tile, pt, sub_mul, one_mul]
    omega

theorem rising_houses (m i j : ℤ) : houses (rising m i j) (up m i j) := by
  rintro _ ⟨d,hl,hr,rfl⟩
  exact has_tile (strand_tile _ _ _ _ hl hr)

def falling (m i j : ℤ) := strand m (i-1,j) (i,j-1) (-m) m
  (fun d => pt m (i,j) d (-1-d)) (fun d => pt m (i,j) d (-d))

theorem falling_net (slot : Down B i j) (cov : required P (down m i j)) : Net P (falling m i j) := by
  have ha := slot.1
  have hb := slot.2.1
  have big := P.big
  have scale := scale_bounds big
  unfold falling
  apply strand_net ha hb (by omega)
  · apply through_of
    intro d
    simp only [withinBox, tile, pt]
    omega
  intro x y h
  have A := P.bound h _ ha
  have C := P.bound h _ hb
  have cut := (fall_iff P.big (P.bound h) slot).mp (cov h)
  simp only [max_le_iff, le_min_iff] at cut
  refine ⟨min (x (i-1,j)) (-y (i-1,j)),by omega,by omega,?_,?_,?_,?_⟩
  all_goals
    try intro d hd hr
    simp only [fitsPoint, fitsTile, withinBox, footprint, place, tile, pt, sub_mul, one_mul]
    omega

theorem falling_houses (m i j : ℤ) : houses (falling m i j) (down m i j) := by
  rintro _ ⟨d,hl,hr,rfl⟩
  exact has_tile (strand_tile _ _ _ _ hl hr)

def pin (m : ℤ) (a z : Addr) := arm m a z ∪ {tile z}

theorem pin_net {a z : Addr} (h : a ∈ B)
    (rule : ∀ ⦃x y⦄, P.accepts x y → fitsTile m x y a z) : Net P (pin m a z) := by
  obtain ⟨u,r,t⟩ := arm_facts P.big a z
  have v : valid (tile z) := by simp [valid,tile]
  have c : realPt z ∈ material {tile z} := by rw [one_face]; exact corner_mem v
  have body := solid_union u (tile_solid z) t c
  refine ⟨body,?_⟩
  intro x y g
  have vz := rule g
  have fit := arm_fits P.big (P.bound g) h
    (within_trans (show withinBox (z,z) (tile z) by simp [withinBox,tile]) vz)
  apply rooted.support _ h
  rw [rooted,pin,material_union,one_face]
  exact ⟨body,.inl r,union_subset fit (within_subset vz)⟩

theorem pin_core (m : ℤ) (a z : Addr) : core m a ∈ pin m a z := .inl (.inl rfl)
theorem pin_house (m : ℤ) (a z : Addr) : houses (pin m a z) {z} := by
  rintro _ rfl
  exact has_tile (.inr rfl)

end SmallCover.Draft.Mesh
