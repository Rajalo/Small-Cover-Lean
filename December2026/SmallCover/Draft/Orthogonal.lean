import SmallCover.Draft.Network

/-! At every boundary point of an expanded finite mesh the domain
is locally a closed half-plane, a closed quadrant, or the union of
two perpendicular closed half-planes. In particular there is no
diagonal point contact. These local models use the actual topology
of the real plane. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Filter Topology
inductive Corner where
  | vertical | horizontal | convex | reflex

def Corner.holds : Corner → Prop → Prop → Prop
  | .vertical, x, _ => x
  | .horizontal, _, y => y
  | .convex, x, y => x ∧ y
  | .reflex, x, y => x ∨ y

def halfAxis (d : Bool) (p x : ℝ) := if d then p ≤ x else x ≤ p

def orthogonal (R : Set Plane) :=
  ∀ p ∈ frontier R, ∃ (i j : Bool) (c : Corner), ∀ᶠ q in 𝓝 p,
    q ∈ R ↔ c.holds (halfAxis i p.1 q.1) (halfAxis j p.2 q.2)

def noOpposite (S : Set Rect) :=
  ∀ e ∈ S, ∀ f ∈ S, e.1.1 ≠ f.2.1 ∧ e.1.2 ≠ f.2.2

theorem thick_separated (S : Set Rect) (K : ℕ) : noOpposite (thick K '' S) := by
  rintro _ ⟨e,_,rfl⟩ _ ⟨f,_,rfl⟩
  exact ⟨opposite_sides K _ _,opposite_sides K _ _⟩

theorem axis_near {l r u : ℝ} {d : Bool} (lr : l < r)
    (left : u = l → d = true) (right : u = r → d = false) :
    ∀ᶠ w in 𝓝 u, w ∈ Icc l r ↔ u ∈ Icc l r ∧ (u ∈ Ioo l r ∨ halfAxis d u w) := by
  rcases lt_trichotomy u l with h|h|h
  · filter_upwards [Iio_mem_nhds h] with w hw
    exact iff_of_false (fun g => (not_le_of_gt hw) g.1) (fun g => (not_le_of_gt h) g.1.1)
  · subst u
    filter_upwards [Iio_mem_nhds lr] with w hw
    simp [halfAxis,left rfl,lr.le,le_of_lt (show w < r from hw)]
  rcases lt_trichotomy u r with g|g|g
  · filter_upwards [Ioo_mem_nhds h g] with w hw
    exact iff_of_true ⟨hw.1.le,hw.2.le⟩ ⟨⟨h.le,g.le⟩,.inl ⟨h,g⟩⟩
  · subst u
    filter_upwards [Ioi_mem_nhds lr] with w hw
    simp [halfAxis,right rfl,lr.le,le_of_lt (show l < w from hw)]
  filter_upwards [Ioi_mem_nhds g] with w hw
  exact iff_of_false (fun z => (not_le_of_gt hw) z.2) (fun z => (not_le_of_gt g) z.1.2)

def localUnion (S : Set Rect) (p : Plane) (x y : Prop) :=
  ∃ e ∈ S, p ∈ box e ∧
    (p.1 ∈ Ioo (e.1.1:ℝ) e.2.1 ∨ x) ∧ (p.2 ∈ Ioo (e.1.2:ℝ) e.2.2 ∨ y)

theorem localUnion_mono {S : Set Rect} {p : Plane} {x y u v : Prop}
    (hx : x → u) (hy : y → v) (g : localUnion S p x y) : localUnion S p u v := by
  obtain ⟨e,h,w,a,b⟩ := g
  exact ⟨e,h,w,a.imp id hx,b.imp id hy⟩

theorem neighborhood_shape {S : Set Rect} (fin : S.Finite) (pos : positive S)
    (sep : noOpposite S) (p : Plane) : ∃ i j : Bool, ∀ᶠ q in 𝓝 p,
      q ∈ material S ↔ localUnion S p (halfAxis i p.1 q.1) (halfAxis j p.2 q.2) := by
  let i := decide (∃ e ∈ S, p.1 = (e.1.1:ℝ))
  let j := decide (∃ e ∈ S, p.2 = (e.1.2:ℝ))
  refine ⟨i,j,?_⟩
  have rect (e : Rect) (he : e ∈ S) : ∀ᶠ q in 𝓝 p,
      q ∈ box e ↔ p ∈ box e ∧
       (p.1 ∈ Ioo (e.1.1:ℝ) e.2.1 ∨ halfAxis i p.1 q.1) ∧
       (p.2 ∈ Ioo (e.1.2:ℝ) e.2.2 ∨ halfAxis j p.2 q.2) := by
    have gx := axis_near (d:=i) (u:=p.1) (Int.cast_lt (R:=ℝ) |>.mpr (pos e he).1)
      (fun h => decide_eq_true ⟨e,he,h⟩) (by
        intro h
        apply decide_eq_false
        rintro ⟨f,hf,w⟩
        exact (sep f hf e he).1 (Int.cast_injective (w.symm.trans h)))
    have gy := axis_near (d:=j) (u:=p.2) (Int.cast_lt (R:=ℝ) |>.mpr (pos e he).2)
      (fun h => decide_eq_true ⟨e,he,h⟩) (by
        intro h
        apply decide_eq_false
        rintro ⟨f,hf,w⟩
        exact (sep f hf e he).2 (Int.cast_injective (w.symm.trans h)))
    filter_upwards [(continuous_fst.tendsto p).eventually gx,
      (continuous_snd.tendsto p).eventually gy] with q a b
    change (q.1 ∈ Icc (e.1.1:ℝ) e.2.1 ∧ q.2 ∈ Icc (e.1.2:ℝ) e.2.2) ↔
      (p.1 ∈ Icc (e.1.1:ℝ) e.2.1 ∧ p.2 ∈ Icc (e.1.2:ℝ) e.2.2) ∧ _
    rw [a,b]
    tauto
  filter_upwards [(eventually_all_finite fin).mpr rect] with q g
  simp only [material,mem_iUnion,exists_prop,localUnion]
  exact exists_congr fun e => and_congr_right (fun he => g e he)

theorem classify_shape (F : Prop → Prop → Prop)
    (mono : ∀ {x y u v : Prop}, (x → u) → (y → v) → F x y → F u v)
    (yes : F True True) (no : ¬F False False) :
    ∃ c : Corner, ∀ x y : Prop, F x y ↔ c.holds x y := by
  by_cases h : F True False <;> by_cases g : F False True
  · refine ⟨.reflex,fun x y => ?_⟩
    change F x y ↔ x ∨ y
    constructor
    · intro z
      by_contra! bad
      exact no (mono bad.1 bad.2 z)
    · rintro (w|w)
      · exact mono (fun _ => w) False.elim h
      · exact mono False.elim (fun _ => w) g
  · refine ⟨.vertical,fun x y => ?_⟩
    change F x y ↔ x
    exact ⟨fun z => Classical.byContradiction fun w => g (mono w (fun _ => trivial) z),
      fun w => mono (fun _ => w) False.elim h⟩
  · refine ⟨.horizontal,fun x y => ?_⟩
    change F x y ↔ y
    exact ⟨fun z => Classical.byContradiction fun w => h (mono (fun _ => trivial) w z),
      fun w => mono False.elim (fun _ => w) g⟩
  · refine ⟨.convex,fun x y => ?_⟩
    change F x y ↔ x ∧ y
    exact ⟨fun z => ⟨Classical.byContradiction fun w => g (mono w (fun _ => trivial) z),
      Classical.byContradiction fun w => h (mono (fun _ => trivial) w z)⟩,
      fun w => mono (fun _ => w.1) (fun _ => w.2) yes⟩

theorem compact_material {S : Set Rect} (fin : S.Finite) : IsCompact (material S) :=
  fin.isCompact_biUnion (fun _ _ => isCompact_Icc.prod isCompact_Icc)

theorem polygon_charts {S : Set Rect} (fin : S.Finite) (pos : positive S)
    (sep : noOpposite S) : orthogonal (material S) := by
  intro p hp
  have pin := (compact_material fin).isClosed.closure_eq ▸ hp.1
  obtain ⟨i,j,h⟩ := neighborhood_shape fin pos sep p
  have yes : localUnion S p True True := by
    obtain ⟨e,he,w⟩ := mem_iUnion₂.mp (show p ∈ material S from pin)
    exact ⟨e,he,w,.inr trivial,.inr trivial⟩
  have no : ¬localUnion S p False False := by
    intro g
    apply hp.2
    apply mem_interior_iff_mem_nhds.mpr
    exact h.mono (fun _ hw => hw.mpr (localUnion_mono False.elim False.elim g))
  obtain ⟨c,hc⟩ := classify_shape (localUnion S p) localUnion_mono yes no
  exact ⟨i,j,c,h.mono (fun _ w => w.trans (hc _ _))⟩

end SmallCover.Draft.Mesh
