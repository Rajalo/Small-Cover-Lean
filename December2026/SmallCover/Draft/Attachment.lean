import SmallCover.Draft.TesterMesh

/-! Fixed block cores and two-segment attachment paths in mesh units. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set

def solid (S : Set Rect) := S.Finite ∧ ordered S ∧ IsConnected (material S)
def joinH (u v : Addr) : Rect := ((min u.1 v.1,u.2),(max u.1 v.1,u.2))
def joinV (u v : Addr) : Rect := ((v.1,min u.2 v.2),(v.1,max u.2 v.2))
def bridge (u v : Addr) : Set Rect := {joinH u v,joinV u v}
def center (m : ℤ) (a : Addr) := pt m a (mid m) (mid m)
def core (m : ℤ) (a : Addr) : Rect :=
  (pt m a m m,pt m a (len m-m) (len m-m))

variable {m : ℤ} {B : Finset Addr} {x y : Signal} {S T : Set Rect} {e f : Rect} {p : Plane}

theorem material_union (S T : Set Rect) : material (S ∪ T) = material S ∪ material T := by
  ext w
  simp only [material,mem_iUnion,exists_prop,mem_union]
  constructor
  · rintro ⟨a,h|h,g⟩
    · exact .inl ⟨a,h,g⟩
    · exact .inr ⟨a,h,g⟩
  · rintro (⟨a,h,g⟩|⟨a,h,g⟩)
    · exact ⟨a,.inl h,g⟩
    · exact ⟨a,.inr h,g⟩

theorem one_face (e : Rect) : material {e} = box e := by simp [material]

theorem solid_one (h : valid e) : solid {e} := by
  refine ⟨finite_singleton _,?_,by rw [one_face]; exact box_connected h⟩
  rintro _ rfl
  exact h

theorem solid_union (hs : solid S) (ht : solid T) (a : p ∈ material S) (b : p ∈ material T) :
    solid (S ∪ T) := by
  refine ⟨hs.1.union ht.1,fun e h => h.elim (hs.2.1 e) (ht.2.1 e),?_⟩
  rw [material_union]
  exact hs.2.2.union ⟨p,a,b⟩ ht.2.2

theorem bridge_facts (u v : Addr) :
    solid (bridge u v) ∧ realPt u ∈ material (bridge u v) ∧ realPt v ∈ material (bridge u v) := by
  have h : valid (joinH u v) := ⟨(min_le_left ..).trans (le_max_left ..),le_rfl⟩
  have g : valid (joinV u v) := ⟨le_rfl,(min_le_left ..).trans (le_max_left ..)⟩
  have a : realPt (v.1,u.2) ∈ box (joinH u v) :=
    ⟨⟨Int.cast_le.mpr (min_le_right ..),Int.cast_le.mpr (le_max_right ..)⟩,le_rfl,le_rfl⟩
  have b : realPt (v.1,u.2) ∈ box (joinV u v) :=
    ⟨⟨le_rfl,le_rfl⟩,Int.cast_le.mpr (min_le_left ..),Int.cast_le.mpr (le_max_left ..)⟩
  have eq : bridge u v = {joinH u v} ∪ {joinV u v} := by ext p; simp [bridge,or_comm]
  rw [eq,material_union,one_face,one_face]
  exact ⟨solid_union (solid_one h) (solid_one g) (by rw [one_face]; exact a)
    (by rw [one_face]; exact b),
    .inl ⟨⟨Int.cast_le.mpr (min_le_left ..),Int.cast_le.mpr (le_max_left ..)⟩,le_rfl,le_rfl⟩,
    .inr ⟨⟨le_rfl,le_rfl⟩,Int.cast_le.mpr (min_le_right ..),Int.cast_le.mpr (le_max_right ..)⟩⟩

theorem bridge_fits {u v : Addr} (a : withinBox (u,u) e) (b : withinBox (v,v) e) :
    material (bridge u v) ⊆ box e := by
  intro p hp
  obtain ⟨r,h,g⟩ := mem_iUnion₂.mp hp
  apply within_subset _ g
  simp only [withinBox] at a b
  rcases h with h|h
  · rw [h]; simp only [withinBox,joinH]; omega
  · obtain rfl : r = joinV u v := h
    simp only [withinBox,joinV]
    omega

theorem core_facts (hm : 4 ≤ m) (a : Addr) :
    valid (core m a) ∧ withinBox (center m a,center m a) (core m a) ∧
    ∀ s t, control m s t → withinBox (tile (pt m a s t)) (core m a) := by
  have := scale_bounds hm
  simp only [core,center,pt,valid,withinBox,tile,control]
  refine ⟨by omega,by omega,?_⟩
  intro s t h
  omega

theorem core_fits (h : bounded m B x y) {a : Addr} (ha : a ∈ B) :
    withinBox (core m a) (footprint m (place m x y a)) := by
  have := h _ ha
  simp only [core,footprint,withinBox,place,pt]
  omega

def arm (m : ℤ) (a v : Addr) := {core m a} ∪ bridge (center m a) v

theorem arm_facts (hm : 4 ≤ m) (a v : Addr) :
    solid (arm m a v) ∧ realPt (center m a) ∈ material (arm m a v) ∧
    realPt v ∈ material (arm m a v) := by
  obtain ⟨hc,midpt,_⟩ := core_facts hm a
  obtain ⟨hp,h1,h2⟩ := bridge_facts (center m a) v
  unfold arm
  rw [material_union,one_face]
  refine ⟨solid_union (solid_one hc) hp ?_ h1,.inr h1,.inr h2⟩
  rw [one_face]
  exact within_subset midpt (corner_mem (e:=(center m a,center m a)) ⟨le_rfl,le_rfl⟩)

theorem arm_fits (hm : 4 ≤ m) (h : bounded m B x y) {a v : Addr} (ha : a ∈ B)
    (hv : withinBox (v,v) (footprint m (place m x y a))) :
    material (arm m a v) ⊆ box (footprint m (place m x y a)) := by
  unfold arm
  rw [material_union,one_face]
  have c := core_fits h ha
  exact union_subset (within_subset c) (bridge_fits (within_trans (core_facts hm a).2.1 c) hv)
end SmallCover.Draft.Mesh
