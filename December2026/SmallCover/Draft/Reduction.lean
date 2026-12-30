import SmallCover.Draft.Gadgets

/-! A set-level transfer through thickening, rescaling and deletion of
channels. No Jordan-curve or algorithmic assertions are built into the
definitions. All unproved inputs to the geometric reduction are parameters. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft
open Gadgets

def Columnar (P : Set Plane) :=
  ∀ x ∈ P, ∃ j : ℤ, (j : ℝ) ≤ x.1 ∧ x.1 ≤ (j : ℝ)+1 ∧
    ∀ s : ℝ, 0 < s → s < 1 → ((j : ℝ)+s,x.2) ∈ P

def LeftQuarter (R : Set Plane) :=
  ∀ x ∈ R, ∃ i : ℤ, (i : ℝ) ≤ x.1 ∧ x.1 ≤ (i : ℝ)+1/4

def cut (P R : Set Plane) := closure (interior P ∩ Rᶜ)

theorem cut_preserves {P R : Set Plane} (reg : closure (interior P) = P)
    (cols : Columnar P) (closed : IsClosed R) (left : LeftQuarter R) :
    PreservesColumns P (cut P R) := by
  constructor
  · exact (closure_mono (Set.inter_subset_left (s := interior P) (t := Rᶜ))).trans reg.subset
  intro x hx
  obtain ⟨j,hj,hj',hall⟩ := cols x hx
  refine subset_closure ⟨j,hj,hj',?_⟩
  intro s hs hs'
  have hn : ((j : ℝ)+s,x.2) ∉ R := by
    intro h
    obtain ⟨i,hi,hi'⟩ := left _ h
    dsimp only at hi hi'
    have h₁ : i < j+1 := by
      have h' : (i : ℝ) < (j : ℝ)+1 := by linarith
      exact_mod_cast h'
    have h₂ : j < i := by
      have h' : (j : ℝ) < (i : ℝ) := by linarith
      exact_mod_cast h'
    omega
  unfold cut
  rw [Set.inter_comm]
  exact closed.isOpen_compl.inter_closure ⟨hn,reg.symm ▸ hall s (by linarith) hs'⟩

theorem cut_iff {P R : Set Plane} (reg : closure (interior P) = P)
    (cols : Columnar P) (closed : IsClosed R) (left : LeftQuarter R)
    (D : ℤ) (K : ℕ) : HasBoxes D (cut P R) K ↔ HasBoxes D P K :=
  restore (cut_preserves reg cols closed left) D K

def grow (F : Set Plane) (r : ℝ) :=
  {p : Plane | ∃ x ∈ F, |p.1-x.1| ≤ r ∧ |p.2-x.2| ≤ r}

theorem grow_forward {F : Set Plane} {r D : ℝ} {K : ℕ} (h : HasBoxes D F K) :
    HasBoxes (D+2*r) (grow F r) K := by
  obtain ⟨u,hu⟩ := h
  refine ⟨fun i => ((u i).1-r,(u i).2-r),?_⟩
  rintro p ⟨x,hx,h1,h2⟩
  obtain ⟨i,hl,hr,hb,ht⟩ := hu x hx
  rw [abs_le] at h1 h2
  refine ⟨i,?_⟩
  simp only [Sq]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith⟩

def stretch (scale : ℝ) (P : Set Plane) :=
  (fun x : Plane => (scale*x.1,scale*x.2)) '' P

theorem stretch_iff (P : Set Plane) {c : ℝ} (hp : 0 < c) (D : ℝ) (K : ℕ) :
    HasBoxes (c*D) (stretch c P) K ↔ HasBoxes D P K := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨fun i => ((u i).1/c,(u i).2/c),?_⟩
    intro x hx
    obtain ⟨i,hl,hr,hb,ht⟩ := hu _ (Set.mem_image_of_mem _ hx)
    dsimp only at hl hr hb ht
    refine ⟨i,?_⟩
    simp only [Sq]
    refine ⟨(div_le_iff₀ hp).mpr (by linarith),?_,(div_le_iff₀ hp).mpr (by linarith),?_⟩
    · rw [← sub_le_iff_le_add,le_div_iff₀ hp]; nlinarith
    · rw [← sub_le_iff_le_add,le_div_iff₀ hp]; nlinarith
  · rintro ⟨u,hu⟩
    refine ⟨fun i => (c*(u i).1,c*(u i).2),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hl,hr,hb,ht⟩ := hu x hx
    refine ⟨i,mul_le_mul_of_nonneg_left hl hp.le,?_,mul_le_mul_of_nonneg_left hb hp.le,?_⟩
    · simpa only [mul_add] using mul_le_mul_of_nonneg_left hr hp.le
    · simpa only [mul_add] using mul_le_mul_of_nonneg_left ht hp.le

def radius (K : ℕ) := 1/(8*K : ℝ)
def scaled (K : ℕ) (F : Set Plane) := stretch (8*K : ℝ) (grow F (radius K))
def side (D : ℤ) (K : ℕ) : ℤ := 8*K*D + 2

/-- Interface to the geometric layout. In particular, the first two
fields are not consequences of the abstract pair-test equivalence. -/
structure Layout (G : ℤ → ℤ → Prop) (m k K : ℕ) (D : ℤ)
    (X : Set (ℤ × ℤ)) (F : Set Plane) : Prop where
  decode : ∀ u : Fin K → Plane, (∀ z ∈ X, ∃ i, Half D (u i) (z.1,z.2)) → System G m k
  realize : System G m k → HasBoxes D F K
  tiles : ∀ z ∈ X, ∀ a b : ℝ, 0 < a → a < 1 → 0 < b → b < 1 →
    ((z.1 : ℝ)+a,(z.2 : ℝ)+b) ∈ F

theorem transfer {G : ℤ → ℤ → Prop} (ir : ∀ a, ¬ G a a)
    {m k K : ℕ} (hk : 0 < K) {D : ℤ} {X : Set (ℤ × ℤ)} {F : Set Plane}
    (layout : Layout G m k K D X F) :
    HasBoxes (side D K) (scaled K F) K ↔ Clique G m k := by
  have eq : (side D K : ℝ) = (8*K : ℝ)*((D : ℝ)+2*radius K) := by
    have hn : (K:ℝ) ≠ 0 := by positivity
    unfold side radius
    push_cast
    field_simp
    ring
  rw [eq,scaled,stretch_iff _ (by positivity),← pair_test G ir]
  constructor
  · intro h
    have eh : 2*radius K = 1/(4*K:ℝ) := by
      have hn : (K:ℝ) ≠ 0 := by positivity
      unfold radius
      field_simp
      ring
    rw [eh] at h
    have sub : F ⊆ grow F (radius K) := by
      have hn : 0 ≤ radius K := by unfold radius; positivity
      exact fun x hx => ⟨x,hx,by simpa using hn,by simpa using hn⟩
    obtain ⟨u,hu⟩ := trim hk D X (grow F (radius K)) (fun z hz a b ha ha' hb hb' =>
      sub (layout.tiles z hz a b ha ha' hb hb')) h
    exact layout.decode u hu
  · exact fun h => grow_forward (layout.realize h)

theorem disco_transfer {G : ℤ → ℤ → Prop} (ir : ∀ a, ¬ G a a)
    {m k K : ℕ} (hk : 0 < K) {D : ℤ} {X : Set (ℤ × ℤ)} {F R : Set Plane}
    (layout : Layout G m k K D X F)
    (reg : closure (interior (scaled K F)) = scaled K F) (cols : Columnar (scaled K F))
    (closed : IsClosed R) (left : LeftQuarter R) :
    HasBoxes (side D K) (cut (scaled K F) R) K ↔ Clique G m k :=
  (cut_iff reg cols closed left _ _).trans (transfer ir hk layout)

end SmallCover.Draft
