import SmallCover.Draft.DistrictSize

/-! The local search on the actual finite incidence database. The proof supplies the shallow-minor certificate for the model checker and counts the oracle calls in terms of the original subdivision. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Grid Exchange Density Finset
def Expansion {C : Type} [DecidableEq C] (N : Set (Finset C)) (d : ℕ) :=
  ∀ (V E : Type) [DecidableEq V] [Fintype V] [Fintype E] (r : ℕ),
    Shallow N V E r →
      (Fintype.card E:ℝ) ≤ 3*Real.exp 1*((((2*r+1)*d:ℕ):ℝ)+1)*Fintype.card V

/-- This general interface is used only to decide FO sentences.
The external bit complexity is separate from the number of queries. -/
abbrev DecisionProvider :=
  ∀ {C : Type} [Fintype C] [DecidableEq C] (N : Set (Finset C)) (d : ℕ),
    rankAtMost N d → Expansion N d → Checker (database N)

variable {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}
  {P : Set XY} {M q : ℕ}

abbrev District (P : Set XY) (M q : ℕ) := Local P (district (M*q)) q
def limit (w b : ℕ) := (w+1)*((b+1)^2+2*b*w)
theorem limit_mono {a b : ℕ} (h : a ≤ b) (k : ℕ) : limit a k ≤ limit b k := by
  unfold limit
  gcongr

theorem solver [Fintype (District P M q)] (provider : DecisionProvider)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler) (T : Cells P)
    (hp : Polygon P) (reg : closure (interior P) = P) (pos : 0 < γ) (le : γ ≤ 1) :
    let N := rows P (district (M*q)) q
    let b := ⌈c/γ^2⌉₊
    let n := T.S.card * (M*q+q)^2
    let d := (q+1)^2
    N.ncard ≤ T.S.card*(M*q)^2 ∧ Fintype.card (District P M q) ≤ n ∧
    ∃ (rank : rankAtMost N d) (exp : Expansion N d) (S : Finset (District P M q)) (t : ℕ),
      Search (provider N d rank exp) d b univ S t ∧ t ≤ limit n b ∧
      closure (interior P ∩ district (M*q)) ⊆ ⋃ i ∈ S, i.val ∧
      ∀ U : Finset (District P M q), closure (interior P ∩ district (M*q)) ⊆ ⋃ i ∈ U, i.val →
        (S.card:ℝ) ≤ (1+γ)*U.card := by
  intro N b n d
  have rank : rankAtMost N d := district_rank
  have exp : Expansion N d := by
    intro V E _ _ _ r J
    exact district_density pub ht hp T reg J
  have openD : IsOpen (district (M*q)) := by
    simp only [district,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt continuous_const (continuous_apply j)).inter
        (isOpen_lt (continuous_apply j) continuous_const)
  have init : feasible N univ := by
    rintro _ ⟨x,hx,rfl⟩
    let j : Fin 2 → Fin (q+1) := fun _ => 0
    have h := batch_piece (P:=P) (x:=x) ⟨hx.1.1,hx.2⟩ hx.1.2
      (show region P q (Grid.pos x j) x ∈ batch P q x from mem_image_of_mem _ (mem_univ j))
    exact ⟨⟨_,h.1⟩,mem_filter.mpr ⟨mem_univ _,h.2⟩,mem_univ _⟩
  obtain ⟨S,t,trace,ok,ratio,calls⟩ := fo_search (provider N d rank exp) rank
    (district_support pub hp T reg).2 pos le univ init
  have size := candidate_size T M q
  refine ⟨row_size T _ _,size,rank,exp,S,t,trace,?_,(district_cover openD S).mp ok,?_⟩
  · rw [card_univ] at calls
    exact calls.trans (limit_mono size b)
  · exact fun U g => ratio U ((district_cover openD U).mpr g)

end SmallCover.Draft.Logic
