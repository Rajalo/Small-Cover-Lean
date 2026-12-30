import SmallCover.Draft.RawCut

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {x : Space} {p : Blade} {u : Bool}
def found (L : List Facet) (p : Blade) (u : Bool) :=
  ∃ f ∈ L, ∃ x ∈ corners f, x ∈ half p u

theorem missing (h : ¬found L p u) {x : Space} (l : f ∈ L) (m : x ∈ panel f) :
    x ∉ half p u := by
  have c : Convex ℝ (half p u)ᶜ := by
    intro y hy z hz s t a b e
    cases u <;> simp [half] at hy hz ⊢ <;>
      nlinarith [mul_le_mul_of_nonneg_left hy a,mul_le_mul_of_nonneg_left hz b,
        congrArg (fun z : ℝ => z * (p.2:ℝ)) e]
  exact convexHull_min (s:=corners f) (fun z hz v => h ⟨f,l,z,hz,v⟩) c m

variable (S : Sheet M L)
include S

theorem absent (h : ¬found L p u) : M ⊆ half p (!u) := by
  intro x m
  obtain ⟨y,hy,z,hz,w,_⟩ := frontier_ends S.op S.compact ⟨x,m⟩ p.1
  rw [S.cover] at hy hz
  obtain ⟨f,l,t⟩ := mem_iUnion₂.mp hy
  obtain ⟨g,b,k⟩ := mem_iUnion₂.mp hz
  have v := missing h l t
  have a := missing h b k
  have r := w _ m
  cases u <;> simp [half] at v a ⊢ <;> linarith

theorem active (p : Blade) (u : Bool) :
    found L p u ↔ (M ∩ half p u).Nonempty := by
  constructor
  · rintro ⟨f,l,x,t,k⟩
    have b : x ∈ frontier M := by
      rw [S.cover]
      exact mem_iUnion₂.mpr ⟨_,l,subset_convexHull ℝ _ t⟩
    exact inter_comm _ _ ▸ mem_closure_iff.mp b.1 _ (open_half p u) k
  rintro ⟨x,m,g⟩
  by_contra no
  have e := absent S no m
  cases u <;> simp [half] at e g <;> linarith

theorem crossing (h : ordinary M p) (l : found L p u) (r : found L p (!u)) :
    transverse M p := by
  rcases h with ⟨s,v⟩|a
  · obtain ⟨x,m,k⟩ := (active S p u).mp l
    obtain ⟨y,t,g⟩ := (active S p (!u)).mp r
    have e := v m
    have b := v t
    cases s <;> cases u <;> simp [half] at k g e b <;> linarith
  exact a

omit S
theorem empty : Sheet ∅ [] := by
  refine ⟨isOpen_empty,by simp,by simp,by simp [flat],by simp,by simp,by simp,by simp⟩

/-- Triangles of the two polygonal parts. Orientation is inherited on an old
piece and determined by the halfspace on the cap. -/
structure Trimmed (M : Set Space) (p : Blade) (u : Bool) (F : List Facet) : Prop where
  localChart : flat (M ∩ half p u)
  cover : (frontier M ∩ closure (half p u)) ∪ (closure M ∩ plane p) = ⋃ f ∈ F, panel f
  proper : ∀ f ∈ F, ∃ x, vol f.1 f.2.1 f.2.2 x ≠ 0
  shared : F.Pairwise meets
  normal : ∀ f ∈ F, (heart f ⊆ half p u ∧ outside M f) ∨
    (heart f ⊆ M ∧ ∀ y, vol f.1 f.2.1 f.2.2 y < 0 ↔ y ∈ half p u)

include S in
theorem finish {F : List Facet} (a : transverse M p) (t : Trimmed M p u F) :
    Sheet (M ∩ half p u) F := by
  refine ⟨S.op.inter (open_half p u),S.compact.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left),regular S.solid S.op _ _,t.localChart,
    (boundary S.op a u).trans t.cover,t.proper,t.shared,?_⟩
  intro f l i j k r s v e
  have h : i • f.1 + j • f.2.1 + k • f.2.2 ∈ heart f := ⟨i,j,k,r,s,v,e,rfl⟩
  rcases t.normal f l with ⟨b,n⟩|⟨b,n⟩
  · filter_upwards [(open_half p u).mem_nhds (b h),n i j k r s v e] with y g w
    simp only [mem_inter_iff,g,and_true,w]
  filter_upwards [S.op.mem_nhds (b h)] with y g
  simp only [mem_inter_iff,g,true_and,n y]

end SmallCover.Draft.Clip.Position.Raw
