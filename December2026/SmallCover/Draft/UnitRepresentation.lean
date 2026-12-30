import SmallCover.Draft.PrintedPolygons

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events
open Exchange Density Relation

def unitPiece (P A : Set XY) :=
  ∃ o y : XY, y ∈ interior P ∩ box o 1 ∧
    A = closure (connectedComponentIn (interior P ∩ box o 1) y)
def insideSquare (o : XY) (s : ℝ) := {x : XY | ∀ i, o i < x i ∧ x i < o i + s}
theorem square_facts (o : XY) :
    Convex ℝ (insideSquare o 1) ∧ closure (insideSquare o 1) = box o 1 := by
  have eq : insideSquare o 1 = univ.pi (fun i => Ioo (o i) (o i + 1)) := by
    ext; simp [insideSquare,Set.mem_pi]
  rw [eq,closure_pi_set]
  refine ⟨convex_pi fun _ _ => convex_Ioo _ _,?_⟩
  have cl (i) : closure (Ioo (o i) (o i+1)) = Icc (o i) (o i+1) := closure_Ioo (by linarith)
  ext; simp only [cl,box,Set.mem_pi,mem_univ,true_implies,mem_Icc,mem_setOf_eq]

variable {s : ℝ} {P A : Set XY}
theorem unit_convert (p : 0 < s) (h : completeAt P s A) :
    unitPiece (shrink p '' P) (shrink p '' A) := by
  obtain ⟨o,y,hy,rfl⟩ := h
  let e := shrink p
  have iff (x : XY) : e x ∈ insideSquare (e o) 1 ↔ x ∈ insideSquare o s := by
    apply forall_congr'
    intro i
    change o i / s < x i / s ∧ x i / s < o i / s+1 ↔ _
    rw [div_lt_div_iff_of_pos_right p,← sub_lt_iff_lt_add',← sub_div,div_lt_iff₀ p,one_mul]
    exact and_congr_right fun _ => by constructor <;> intro w <;> linarith
  have im : e '' insideSquare o s = insideSquare (e o) 1 := by
    ext t
    obtain ⟨x,rfl⟩ := e.surjective t
    rw [e.injective.mem_set_image,iff]
  have g : e '' (interior P ∩ insideSquare o s) =
      interior (e '' P) ∩ insideSquare (e o) 1 := by
    rw [image_inter e.injective,e.image_interior,im]
  have m : e y ∈ interior (e '' P) ∩ insideSquare (e o) 1 := by
    rw [← g];exact mem_image_of_mem _ hy
  have hy' : y ∈ interior P ∩ insideSquare o s := hy
  obtain ⟨cv,cl⟩ := square_facts (e o)
  have z := completion_at_interior isOpen_interior cv m
  rw [cl] at z
  refine ⟨e o,e y,⟨m.1,cl ▸ subset_closure m.2⟩,?_⟩
  change e '' closure (connectedComponentIn (interior P ∩ insideSquare o s) y) = _
  rw [e.image_closure,e.image_connectedComponentIn hy',g]
  exact z.symm

/-- The representation input chooses points in the components of the
open overlay, with no prescribed choice of marked points. -/
def UnitOverlay (K : RegionClass) :=
  ∀ (P : Set XY), Polygon P → ∀ {I : Type} [Fintype I] (A : I → Set XY),
    Function.Injective A → (∀ i, unitPiece P (A i)) → P ⊆ ⋃ i, A i →
    ∃ (R : I → Set XY) (Y : Set XY), K I R ∧ Y.Finite ∧
      (∀ x ∈ clean P A, ∃ y ∈ Y, y ∈ connectedComponentIn (clean P A) x) ∧
      ∀ i, A i ∩ Y = R i ∩ Y

theorem pattern {U W : Set XY} {x y : XY} (sub : ∀ z ∈ W, z ∉ frontier U)
    (m : y ∈ connectedComponentIn W x) : x ∈ U ↔ y ∈ U := by
  let C := connectedComponentIn W x
  have xw : x ∈ W := connectedComponentIn_nonempty_iff.mp ⟨_,m⟩
  have xc : x ∈ C := mem_connectedComponentIn xw
  have cover : C ⊆ interior U ∪ (closure U)ᶜ := by
    intro z w
    exact or_iff_not_imp_right.mpr (fun g => by_contradiction fun v =>
      sub z (connectedComponentIn_subset _ _ w) ⟨not_not.mp g,v⟩)
  have go (u) (a : u ∈ C) (b : u ∈ U) : C ⊆ U := by
    have op := (cover a).resolve_right (fun g => g (subset_closure b))
    have d : Disjoint (interior U) (closure U)ᶜ := disjoint_left.mpr
      fun z h l => l (subset_closure (interior_subset h))
    exact (isPreconnected_connectedComponentIn.subset_left_of_subset_union
      isOpen_interior isClosed_closure.isOpen_compl d cover ⟨_,a,op⟩).trans interior_subset
  exact ⟨fun g => go x xc g m,fun g => go y m g xc⟩

theorem represent_unit {K : RegionClass} (c : UnitOverlay K) : Representation Polygon K := by
  intro P h s p I fi A inj u cov
  let e := shrink p
  let B := fun i => e '' A i
  have g : Function.Injective B := e.injective.image_injective.comp inj
  have w : e '' P ⊆ ⋃ i, B i := by unfold B;rw [← image_iUnion];exact image_mono cov
  obtain ⟨R,Y,k,_,cells,same⟩ := c _ (unit_domain h p) B g (fun i => unit_convert p (u i)) w
  refine ⟨R,k,fun x hx a => ?_⟩
  have mx : e x ∈ clean (e '' P) B := by
    constructor
    · rw [← e.image_interior];exact mem_image_of_mem _ hx
    intro i
    rw [show B i = e '' A i by rfl,← e.image_frontier,e.injective.mem_set_image];exact a i
  obtain ⟨y,my,q⟩ := cells _ mx
  refine ⟨y,fun i => ?_⟩
  have l := pattern (U:=B i) (fun _ t => t.2 i) q
  have r : y ∈ B i ∩ Y ↔ y ∈ R i ∩ Y := by rw [same i]
  change x ∈ A i ↔ _
  have m : e x ∈ B i ↔ x ∈ A i := e.injective.mem_set_image
  rw [← m]
  exact l.trans (by simpa [my] using r)

end SmallCover.Draft.Scheme.Citations

