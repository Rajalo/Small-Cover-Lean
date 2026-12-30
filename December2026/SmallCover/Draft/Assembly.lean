import SmallCover.Draft.Backbone

/-! Gluing finite mesh pieces at block roots. The material is chosen
before the placement. For a placement, take the union of all connected
subfamilies in a block's square that touch the block root. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

structure Policy (m : ℤ) (B : Finset Addr) where
  big : 4 ≤ m
  accepts : Signal → Signal → Prop
  bound : ∀ {x y}, accepts x y → bounded m B x y

def rooted (m : ℤ) (x y : Signal) (a : Addr) (S : Set Rect) :=
  solid S ∧ realPt (center m a) ∈ material S ∧ material S ⊆ box (footprint m (place m x y a))

def supported (m : ℤ) (B : Finset Addr) (x y : Signal) (S : Set Rect) :=
  ∀ e ∈ S, ∃ a ∈ B, ∃ T ⊆ S, e ∈ T ∧ rooted m x y a T

variable {m : ℤ} {B : Finset Addr} {x y : Signal} {a : Addr} {S T : Set Rect}

structure Net (P : Policy m B) (S : Set Rect) : Prop where
  body : solid S
  realize : ∀ {x y}, P.accepts x y → supported m B x y S

variable {P : Policy m B}

def houses (S : Set Rect) (X : Set Addr) :=
  ∀ z ∈ X, box (tile z) ⊆ material S

theorem material_mono (h : S ⊆ T) : material S ⊆ material T := by
  intro p hp
  obtain ⟨e,he,g⟩ := mem_iUnion₂.mp hp
  exact mem_iUnion₂.mpr ⟨e,h he,g⟩

theorem houses.weaken {X : Set Addr} (h : houses S X) (sub : S ⊆ T) : houses T X :=
  fun _ hz => (h _ hz).trans (material_mono sub)

theorem houses.tiles_subset {X : Set Addr} (h : houses S X) : tiles X ⊆ material S := by
  intro p hp
  obtain ⟨_,⟨z,hz,rfl⟩,g⟩ := mem_iUnion₂.mp hp
  exact h z hz g

theorem houses_union {X Y : Set Addr} :
    houses S (X ∪ Y) ↔ houses S X ∧ houses S Y :=
  ⟨fun h => ⟨fun z g => h z (.inl g),fun z g => h z (.inr g)⟩,
   fun h z g => g.elim (h.1 z) (h.2 z)⟩

theorem houses_all {I : Type} {X : I → Set Addr} :
    houses S (⋃ i, X i) ↔ ∀ i, houses S (X i) := by
  refine ⟨fun h i z g => h z (mem_iUnion.mpr ⟨i,g⟩),?_⟩
  intro h z g
  obtain ⟨i,hz⟩ := mem_iUnion.mp g
  exact h i z hz

theorem core_root (hm : 4 ≤ m) (inc : core m a ∈ S) :
    realPt (center m a) ∈ material S := by
  have v : valid (center m a,center m a) := ⟨le_rfl,le_rfl⟩
  exact mem_iUnion₂.mpr ⟨_,inc,within_subset (core_facts hm a).2.1 (corner_mem v)⟩

theorem own_core (hm : 4 ≤ m) (h : bounded m B x y) (ha : a ∈ B) :
    rooted m x y a {core m a} := by
  refine ⟨solid_one (core_facts hm a).1,core_root hm (mem_singleton _),?_⟩
  rw [one_face]
  exact within_subset (core_fits h ha)

theorem rooted.support (h : rooted m x y a S) (ha : a ∈ B) : supported m B x y S :=
  fun _ he => ⟨a,ha,S,Subset.rfl,he,h⟩

theorem supported.union (h : supported m B x y S) (g : supported m B x y T) :
    supported m B x y (S ∪ T) := by
  rintro e (he|he)
  · obtain ⟨v,hv,U,hu,w⟩ := h e he
    exact ⟨v,hv,U,hu.trans subset_union_left,w⟩
  · obtain ⟨v,hv,U,hu,w⟩ := g e he
    exact ⟨v,hv,U,hu.trans subset_union_right,w⟩

theorem Net.join (h : Net P S) (g : Net P T) (u : core m a ∈ S) (v : core m a ∈ T) :
    Net P (S ∪ T) :=
  ⟨solid_union h.body g.body (core_root P.big u) (core_root P.big v),
    fun w => (h.realize w).union (g.realize w)⟩

theorem Net.star {I : Type} [Finite I] [Nonempty I] {f : I → Set Rect}
    (h : ∀ i, Net P (f i)) (hub : ∀ i, core m a ∈ f i) : Net P (⋃ i, f i) := by
  have all : ∀ i, f i ⊆ ⋃ i, f i := fun i => subset_iUnion f i
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨⟨finite_iUnion (fun j => (h j).body.1),?_,
    ⟨⟨_,core_root P.big (all i (hub i))⟩,isPreconnected_of_forall (realPt (center m a)) ?_⟩⟩,?_⟩
  · intro e he
    obtain ⟨j,ej⟩ := mem_iUnion.mp he
    exact (h j).body.2.1 e ej
  · intro p hp
    obtain ⟨e,he,g⟩ := mem_iUnion₂.mp hp
    obtain ⟨j,ej⟩ := mem_iUnion.mp he
    exact ⟨material (f j),material_mono (all j),core_root P.big (hub j),
      mem_iUnion₂.mpr ⟨e,ej,g⟩,(h j).body.2.2.2⟩
  · intro x y hw e he
    obtain ⟨j,ej⟩ := mem_iUnion.mp he
    obtain ⟨v,hv,U,hu,w⟩ := (h j).realize hw e ej
    exact ⟨v,hv,U,hu.trans (all j),w⟩

def groupAt (m : ℤ) (x y : Signal) (a : Addr) (S : Set Rect) :=
  {e | ∃ T ⊆ S, e ∈ T ∧ rooted m x y a T}

theorem group_subset : groupAt m x y a S ⊆ S := by
  rintro _ ⟨_,h,g,_⟩
  exact h g

theorem group_rooted (hm : 4 ≤ m) (h : bounded m B x y) (hs : solid S) (ha : a ∈ B)
    (hc : core m a ∈ S) : rooted m x y a (groupAt m x y a S) := by
  have inc : core m a ∈ groupAt m x y a S :=
    ⟨_,singleton_subset_iff.mpr hc,mem_singleton _,own_core hm h ha⟩
  have r := core_root hm inc
  refine ⟨⟨hs.1.subset group_subset,fun e he => hs.2.1 e (group_subset he),
    ⟨⟨_,r⟩,isPreconnected_of_forall (realPt (center m a)) ?_⟩⟩,r,?_⟩
  · intro p hp
    obtain ⟨e,⟨U,hu,he,g⟩,w⟩ := mem_iUnion₂.mp hp
    exact ⟨material U,material_mono (fun z hz => ⟨U,hu,hz,g⟩),
       g.2.1,mem_iUnion₂.mpr ⟨e,he,w⟩,g.1.2.2.2⟩
  · intro p hp
    obtain ⟨e,⟨U,_,he,g⟩,w⟩ := mem_iUnion₂.mp hp
    exact g.2.2 (mem_iUnion₂.mpr ⟨e,he,w⟩)

theorem Net.assemble (n : Net P S) (hc : ∀ v ∈ B, core m v ∈ S) (w : P.accepts x y) :
    meshPlan (len m) (material S) B.card := by
  let e : B ≃ Fin B.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  refine ⟨fun i => groupAt m x y (e.symm i).val S,?_,?_⟩
  · apply Subset.antisymm (iUnion_subset fun _ => material_mono group_subset)
    intro p hp
    obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp hp
    obtain ⟨a,ha,g⟩ := n.realize w f hf
    apply mem_iUnion.mpr
    refine ⟨e ⟨a,ha⟩,?_⟩
    rw [Equiv.symm_apply_apply]
    exact mem_iUnion₂.mpr ⟨f,g,hp⟩
  · intro i
    obtain ⟨⟨fin,ord,conn⟩,_,fit⟩ :=
      group_rooted P.big (P.bound w) n.body (e.symm i).property (hc _ (e.symm i).property)
    exact ⟨fin,ord,conn,_,fun _ g => face_square (fit g)⟩

end SmallCover.Draft.Mesh
