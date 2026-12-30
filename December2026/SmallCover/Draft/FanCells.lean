import SmallCover.Draft.Conforming

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

/-! Incidence and separation of the faces of an affine arrangement, including repeated planes and zero rows. -/
structure Atlas (J : Type) where
  f : J → Space →L[ℝ] ℝ
  b : J → ℝ

variable {J : Type} (D : Atlas J)
def val (x : Space) (i : J) := affineValue (D.f i) (D.b i) x
def key (x : Space) := fun i => affineSign (val D x i)
def cell (x : Space) := affineCell D.f D.b (key D x)
def down (a b : Space) := SignFace (key D b) (key D a)
def drop (a b : Space) := down D a b ∧ key D a ≠ key D b
def marked (P : Set Space) := ∀ x y, key D x = key D y → (x ∈ P ↔ y ∈ P)

variable {D} {a b c x y : Space} {P : Set Space}
theorem here (D : Atlas J) (x) : x ∈ cell D x := fun _ => affineSign_holds _
theorem inside : x ∈ cell D a ↔ key D x = key D a := by
  exact ⟨fun h => funext fun i => (AffineSign.holds_iff _ _).mp (h i),
    fun h i => (AffineSign.holds_iff _ _).mpr (congrFun h i)⟩

theorem base : down D a a := fun _ => .inr rfl
theorem down.comp (u : down D a b) (v : down D b c) : down D a c := by
  intro i
  rcases v i with h|h
  · exact Or.inl h
  rw [h]
  exact u i

theorem down.anti (u : down D a b) (v : down D b a) : key D a = key D b := by
  funext i
  rcases u i with h|h
  · rcases v i with k|k
    · exact k.trans h.symm
    exact k
  exact h.symm

theorem drop.further (u : drop D a b) (v : down D b c) : drop D a c := by
  refine ⟨u.1.comp v,fun h => u.2 (u.1.anti ?_)⟩
  unfold down at *
  rw [h]; exact v

theorem closer : x ∈ closure (cell D a) ↔ down D a x :=
  mem_closure_affineCell_iff_signFace D.f D.b _ _ ⟨a,here D a⟩ (here D x)

theorem drop.cut (u : drop D a b) :
    ∃ i, val D a i ≠ 0 ∧ val D b i = 0 := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp u.2
  have z := (u.1 i).resolve_right (Ne.symm h)
  refine ⟨i,fun w => h (?_ : key D a i = key D b i),?_⟩
  · rw [z]; exact (AffineSign.holds_iff .zero _).mp w
  exact (AffineSign.holds_iff .zero _).mpr z

theorem down.zero (u : down D a b) (i : J) (e : val D a i = 0) : val D b i = 0 := by
  have z : key D a i = .zero := (AffineSign.holds_iff .zero _).mp e
  exact (AffineSign.holds_iff .zero _).mpr ((u i).elim id (·.trans z))

theorem down.weak (h : down D a b) (i : J) : (key D a i).weak (val D b i) :=
  (AffineSign.weak_iff_face _ _ (here D b i)).mpr (h i)

theorem level (u : down D a b) (g : x ∈ openSegment ℝ a b) : key D x = key D a := by
  obtain ⟨r,s,hr,hs,e,rfl⟩ := g
  apply inside.mp
  intro i
  rw [affineValue_combo _ _ _ _ _ _ e]
  have k := here D a i
  have w := u.weak i
  unfold val at w
  cases h : key D a i <;> rw [h] at k w <;> simp only [AffineSign.holds,AffineSign.weak] at *
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hr k) (mul_nonpos_of_nonneg_of_nonpos hs.le w)
  · rw [k,w];ring
  exact add_pos_of_pos_of_nonneg (mul_pos hr k) (mul_nonneg hs.le w)

theorem outer [Finite J] (D : Atlas J) {x} (m : x ∈ closure P) :
    ∃ y ∈ P, down D y x := by
  have s : P ⊆ ⋃ t : J → AffineSign, if (affineCell D.f D.b t ∩ P).Nonempty then
      affineCell D.f D.b t else ∅ := by
    intro w hw
    exact mem_iUnion.mpr ⟨key D w,by rw [if_pos ⟨w,here D w,hw⟩];exact here D w⟩
  have g := closure_mono s m
  rw [closure_iUnion_of_finite] at g
  obtain ⟨t,ht⟩ := mem_iUnion.mp g
  split at ht
  · rename_i yes
    obtain ⟨y,hy,p⟩ := yes
    have q : key D y = t := funext fun i => (AffineSign.holds_iff _ _).mp (hy i)
    exact ⟨y,p,closer.mp (by unfold cell; rw [q];exact ht)⟩
  simp at ht

theorem marked.outside (h : marked D P) : marked D Pᶜ :=
  fun x y e => not_congr (h x y e)
theorem marked.rim [Finite J] (h : marked D P) (cl : IsClosed P) :
    x ∈ frontier P ↔ x ∈ P ∧ ∃ y ∉ P, down D y x := by
  rw [show frontier P = closure P ∩ closure Pᶜ by rw [closure_compl];rfl,cl.closure_eq]
  simp only [mem_inter_iff]
  refine and_congr_right fun _ => ⟨outer D,?_⟩
  rintro ⟨y,hy,g⟩
  exact closure_mono (s:=cell D y) (fun z hz => (h.outside y z (inside.mp hz).symm).mp hy)
    (closer.mpr g)

theorem marked.front [Finite J] (h : marked D P) (cl : IsClosed P) : marked D (frontier P) := by
  intro x y e
  rw [h.rim cl,h.rim cl,h x y e]
  simp only [down,e]

theorem marked.descend (h : marked D P) (cl : IsClosed P) (ha : a ∈ P) (u : down D a b) :
    b ∈ P :=
  closure_minimal (s:=cell D a) (fun z hz => (h z a (inside.mp hz)).mpr ha) cl (closer.mpr u)
end SmallCover.Draft.Stars.Fans

