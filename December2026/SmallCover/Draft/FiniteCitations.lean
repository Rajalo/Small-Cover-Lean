import SmallCover.Draft.DistrictSupport

/-! To use the published planar statements it suffices to prescribe finitely many clean points with distinct membership patterns. The same finite choice principle turns support for finite demands into support for all points. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Exchange Relation Density
variable {Polygon : Set XY → Prop} {K : RegionClass} {c : ℝ}

theorem representatives {I : Type} [Fintype I] (A : I → Set XY) (D : Set XY) :
    ∃ Y ⊆ D, Y.Finite ∧ InjOn (atPoint A) Y ∧
      ∀ x ∈ D, ∃ y ∈ Y, ∀ i, x ∈ A i ↔ y ∈ A i := by
  let Z := atPoint A '' D
  have take (z : Z) : ∃ y ∈ D, atPoint A y = z.val := z.property
  choose pick hp he using take
  refine ⟨range pick,range_subset_iff.mpr hp,finite_range _,?_,?_⟩
  · rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩ g
    rw [he,he] at g
    exact congrArg pick (Subtype.ext g)
  intro x hx
  let z : Z := ⟨atPoint A x,mem_image_of_mem _ hx⟩
  refine ⟨pick z,mem_range_self _,fun i => ?_⟩
  have eq : atPoint A (pick z) = atPoint A x := he z
  have iff : i ∈ atPoint A x ↔ i ∈ atPoint A (pick z) := by rw [eq]
  simpa only [atPoint,sigOf,Finset.mem_filter,Finset.mem_univ,true_and] using iff

def clean {I : Type} (P : Set XY) (A : I → Set XY) :=
  {x | x ∈ interior P ∧ ∀ i, x ∉ frontier (A i)}
def MarkedRepresentation (Polygon : Set XY → Prop) (K : RegionClass) :=
  ∀ (P : Set XY), Polygon P → ∀ s : ℝ, 0 < s → ∀ {I : Type} [Fintype I]
    (A : I → Set XY), Function.Injective A → (∀ i, completeAt P s (A i)) →
    P ⊆ ⋃ i, A i → ∀ Y ⊆ clean P A, Y.Finite → InjOn (atPoint A) Y →
      ∃ R : I → Set XY, K I R ∧ ∀ i, A i ∩ Y = R i ∩ Y

theorem represent (pub : MarkedRepresentation Polygon K) : Representation Polygon K := by
  intro P hp s pos I inst A inj good covers
  obtain ⟨Y,inD,fin,distinct,rep⟩ := representatives A (clean P A)
  obtain ⟨R,kr,eq⟩ := pub P hp s pos A inj good covers Y inD fin distinct
  refine ⟨R,kr,?_⟩
  intro x hx away
  obtain ⟨y,m,g⟩ := rep x ⟨hx,away⟩
  refine ⟨y,fun i => (g i).trans ?_⟩
  have t : y ∈ A i ∩ Y ↔ y ∈ R i ∩ Y := by rw [eq]
  simpa [m] using t

def FiniteSupport (K : RegionClass) :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] (R : I → Set XY), K I R →
    ∀ (T : Finset I) (Y : Set XY), Y.Finite → ∃ G : I → I → Prop, Nonempty (Drawing G) ∧
    ∀ x ∈ Y, ∀ u ∈ atPoint R x ∩ T, ∀ v ∈ atPoint R x ∩ T,
      ReflTransGen (fun u y => G u y ∧ y ∈ atPoint R x ∩ T) u v

theorem support (pub : FiniteSupport K) : DualSupport K := by
  intro I inst eqI R kr T
  obtain ⟨Y,_,fin,_,rep⟩ := representatives R univ
  obtain ⟨G,draw,g⟩ := pub R kr T Y fin
  refine ⟨G,draw,fun x => ?_⟩
  obtain ⟨y,m,e⟩ := rep x (mem_univ x)
  have eq : atPoint R x = atPoint R y := by
    ext i
    simpa only [atPoint,sigOf,Finset.mem_filter,Finset.mem_univ,true_and] using e i
  rw [eq]
  exact g y m

theorem cited (her : Hereditary K) (rep : MarkedRepresentation Polygon K)
    (fs : FiniteSupport K) (swap : DiscreteExchange K c) : PlanarResults Polygon K c :=
  ⟨her,represent rep,support fs,swap⟩

end SmallCover.Draft.Scheme
