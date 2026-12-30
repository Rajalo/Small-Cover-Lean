import SmallCover.Draft.District

/-! Restriction of the global representation to a district and the resulting approximation and expansion bounds. External results are arguments of the statements. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Exchange
set_option maxHeartbeats 2200000

open Grid Set Density
def completeAt (P : Set XY) (a : ℝ) (A : Set XY) : Prop :=
  ∃ o : XY, ∃ y ∈ interior P ∩ {x | ∀ i, o i < x i ∧ x i < o i + a},
    A = closure (connectedComponentIn (interior P ∩ {x | ∀ i, o i < x i ∧ x i < o i + a}) y)

/-- Incidence consequence of Aamand et al., Lemma 3, in arbitrary
length units. For each interior point outside every frontier one
takes the representative of the open face containing it. -/
def Representation (Polygon : Set XY → Prop) (K : RegionClass) :=
  ∀ (P : Set XY), Polygon P → ∀ a : ℝ, 0 < a → ∀ {I : Type} [Fintype I]
    (A : I → Set XY), Function.Injective A → (∀ i, completeAt P a (A i)) →
    P ⊆ ⋃ i, A i → ∃ R : I → Set XY, K I R ∧
      ∀ x ∈ interior P, (∀ i, x ∉ frontier (A i)) → ∃ y, ∀ i, x ∈ A i ↔ y ∈ R i

structure PlanarResults (Polygon : Set XY → Prop) (K : RegionClass) (c : ℝ) : Prop where
  restriction : Hereditary K
  representation : Representation Polygon K
  support : DualSupport K
  exchange : DiscreteExchange K c

variable {Polygon : Set XY → Prop} {K : RegionClass} {c : ℝ}
  {P U : Set XY} {q : ℕ} [Fintype (Local P U q)]
theorem district_support (pub : PlanarResults Polygon K c) (hp : Polygon P)
    (T : Cells P) (reg : closure (interior P) = P) :
    PlaneSupports (rows P U q) ∧ ExchangeBound (rows P U q) c := by
  let I := Local P univ q
  letI : Fintype I := (family_finite T q univ).fintype
  let A : I → Set XY := Subtype.val
  have all : ∀ i, completeAt P ((q:ℝ)+1) (A i) := by
    rintro ⟨_,z,_,y,h,rfl⟩
    have he : {x : XY | ∀ i, (z i:ℝ) < x i ∧ x i < z i + ((q:ℝ)+1)} = win q z := by
      simp only [win,add_assoc]
    refine ⟨fun i => z i,y,by rw [he]; exact h,by rw [he]; rfl⟩
  have cov : P ⊆ ⋃ i, A i := by
    intro x hx
    obtain ⟨B,hB,h⟩ := mem_iUnion₂.mp (all_pieces_cover T reg q hx)
    exact mem_iUnion.mpr ⟨⟨B,hB⟩,h⟩
  obtain ⟨R,kr,rep⟩ := pub.representation P hp _ (by positivity) A Subtype.val_injective all cov
  have sub : pieces P q U ⊆ pieces P q univ := by
    rintro _ ⟨z,_,y,h,rfl⟩
    exact ⟨z,⟨y,mem_univ _,h.2⟩,y,h,rfl⟩
  let e : Local P U q ↪ I := ⟨fun i => ⟨i.val,sub i.property⟩,
    fun _ _ eq => Subtype.ext (congrArg (fun a : I => a.val) eq)⟩
  have patterns (x) (hx : x ∈ testSet P U) :
      ∃ y, atPoint (fun i : Local P U q => i.val) x = atPoint (R ∘ e) y := by
    have clean (i : I) : x ∉ frontier (A i) := by
      rw [frontier,(piece_closed i.property).closure_eq]
      exact fun h => h.2 (piece_batch i.property ⟨hx.1.1,hx.2⟩ h.1).2
    obtain ⟨y,hy⟩ := rep x hx.1.1 clean
    refine ⟨y,?_⟩
    ext i
    simp only [atPoint,sigOf,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hy (e i)
  obtain ⟨Y,hy,eq⟩ := choose_patterns _ _ _ patterns
  change rows P U q = _ at eq
  rw [eq]
  exact discrete_transfer pub.support pub.exchange (pub.restriction kr e) hy

theorem district_density {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (pub : PlanarResults Polygon K c) (euler : AlmostEuler) (hp : Polygon P)
    (T : Cells P) (reg : closure (interior P) = P) {r : ℕ}
    (J : Shallow (rows P U q) V E r) :
    (Fintype.card E:ℝ) ≤ 3 * Real.exp 1 * ((((2*r+1)*(q+1)^2:ℕ):ℝ)+1) * Fintype.card V :=
  planar_density euler J district_rank (district_support pub hp T reg).1

theorem connected_district (pub : PlanarResults Polygon K c) (hp : Polygon P)
    (T : Cells P) (reg : closure (interior P) = P) (op : IsOpen U)
    {γ : ℝ} (hγ : 0 < γ) (hγ' : γ ≤ 1) (O : Finset (Set XY))
    (old : ∀ A ∈ O, Good P q A) (cov : P ⊆ covered O) :
    ∃ (S : Finset (Local P U q)) (n : ℕ), Path (rows P U q) ⌈c/γ^2⌉₊ Finset.univ S n ∧
      n ≤ Fintype.card (Local P U q) ∧ closure (interior P ∩ U) ⊆ ⋃ i ∈ S, i.val ∧
      (S.card:ℝ) ≤ (1+γ)*(O.filter fun A => (interior A ∩ U).Nonempty).card := by
  obtain ⟨A,fa,ca⟩ := district_round op O old cov
  obtain ⟨S,n,p,l,f,b⟩ := approximate fa γ _ (fun B fb =>
    (district_support pub hp T reg).2 γ hγ hγ' B A fb fa)
  exact ⟨S,n,p,l,(district_cover op S).mp f,
    b.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast ca) (by positivity))⟩

end SmallCover.Draft.Exchange
