import SmallCover.Imports

/-! Section 7. A finite row dynamic program with dominance pruning.
A placement is available for a consecutive interval [first,last].
Rows start at zero. Placements already alive in row zero have first = 0. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Sweep

variable {C : Type} [DecidableEq C] [Fintype C]
abbrev Entry (C : Type) := Finset C × ℕ
structure Instance (C : Type) where
  first : C → ℕ
  last : C → ℕ
  needs : ℕ → Finset (Finset C)
  valid : ∀ n X, X ∈ needs n → ∀ i ∈ X, first i ≤ n ∧ n ≤ last i

variable (D : Instance C)
def front (n : ℕ) (A : Finset C) := A.filter fun i => n ≤ D.last i
def newAt (n : ℕ) := Finset.univ.filter fun i : C => D.first i = n
def fits (n : ℕ) (A : Finset C) := ∀ X ∈ D.needs n, ∃ i ∈ A, i ∈ X
def covers (n : ℕ) (A : Finset C) := ∀ r < n, fits D r A
def trimCost (T : Finset (Entry C)) :=
  T.filter fun a => ∀ b ∈ T, b.1 = a.1 → a.2 ≤ b.2
def extend (n : ℕ) (a : Entry C) :=
  (((newAt D n).powerset).filter fun B => fits D n (a.1 ∪ B)).image
    fun B => (front D (n+1) (a.1 ∪ B),a.2+B.card)
def table : ℕ → Finset (Entry C)
  | 0 => {(∅,0)}
  | n+1 => trimCost ((table n).biUnion (extend D n))

omit [Fintype C] in
theorem keep_min (T : Finset (Entry C)) {S : Finset C} {k : ℕ} (h : (S,k) ∈ T) :
    ∃ l ≤ k, (S,l) ∈ trimCost T := by
  let R := T.filter fun a => a.1 = S
  have hr : (S,k) ∈ R := Finset.mem_filter.mpr ⟨h,rfl⟩
  obtain ⟨⟨A,l⟩,hl,hmin⟩ := Finset.exists_min_image R Prod.snd ⟨_,hr⟩
  obtain ⟨ht,he⟩ := Finset.mem_filter.mp hl
  change A = S at he
  subst A
  exact ⟨l,hmin _ hr,Finset.mem_filter.mpr ⟨ht,fun b hb hbs =>
    hmin b (Finset.mem_filter.mpr ⟨hb,hbs⟩)⟩⟩

omit [Fintype C] in
theorem unique_cost (T : Finset (Entry C)) {A : Finset C} {k l : ℕ}
    (hk : (A,k) ∈ trimCost T) (hl : (A,l) ∈ trimCost T) : k = l :=
  le_antisymm ((Finset.mem_filter.mp hk).2 _ (Finset.mem_filter.mp hl).1 rfl)
    ((Finset.mem_filter.mp hl).2 _ (Finset.mem_filter.mp hk).1 rfl)

omit [Fintype C] in
theorem expire (n : ℕ) (A B : Finset C) :
    front D (n+1) (front D n A ∪ B) = front D (n+1) (A ∪ B) := by
  ext i
  simp only [front,Finset.mem_filter,Finset.mem_union]
  have : n+1 ≤ D.last i → n ≤ D.last i := by omega
  tauto

omit [Fintype C] [DecidableEq C] in
theorem fits_mono {n : ℕ} {A B : Finset C} (h : fits D n A) (sub : A ⊆ B) : fits D n B := by
  intro X hx
  obtain ⟨i,hi,hit⟩ := h X hx
  exact ⟨i,sub hi,hit⟩

/-- Every retained entry reconstructs a feasible prefix, with exact cost. -/
theorem sound (n : ℕ) (a : Entry C) (ha : a ∈ table D n) :
    ∃ A, (∀ i ∈ A, D.first i < n) ∧ covers D n A ∧
      a.1 = front D n A ∧ a.2 = A.card := by
  induction n generalizing a with
  | zero =>
    simp only [table,Finset.mem_singleton] at ha
    subst a
    exact ⟨∅,by simp,by simp [covers],by simp [front],rfl⟩
  | succ n ih =>
    rw [table,trimCost] at ha
    obtain ⟨b,hb,hg⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp ha).1
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hg
    obtain ⟨hs,hrow⟩ := Finset.mem_filter.mp hB
    have born (i) (hi : i ∈ B) : D.first i = n :=
      (Finset.mem_filter.mp ((Finset.mem_powerset.mp hs) hi)).2
    obtain ⟨A,hA,hc,hf,hk⟩ := ih b hb
    have dis : Disjoint A B := Finset.disjoint_left.mpr fun i hi hj =>
      (hA i hi).ne (born i hj)
    refine ⟨A ∪ B,?_,?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with h|h
      · exact Nat.lt_succ_of_lt (hA i h)
      · rw [born i h]; omega
    · intro r hr
      by_cases he : r = n
      · subst r
        rw [hf] at hrow
        exact fits_mono D hrow (Finset.union_subset_union (Finset.filter_subset _ _) (by rfl))
      exact fits_mono D (hc r (by omega)) Finset.subset_union_left
    · simp only [hf,expire]
    · simp only [hk,Finset.card_union_of_disjoint dis]

/-- Any feasible solution has a surviving entry costing no more, even if
pruning changes the choices already forgotten by the sweep. -/
theorem complete (n : ℕ) (A : Finset C) (h : covers D n A) :
    ∃ k ≤ (A.filter fun i => D.first i < n).card,
      (front D n (A.filter fun i => D.first i < n),k) ∈ table D n := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,by simp [table,front]⟩
  | succ n ih =>
    let S := A.filter fun i => D.first i < n
    let B := A.filter fun i => D.first i = n
    obtain ⟨k,hk,hk'⟩ := ih (fun r hr => h r (Nat.lt_succ_of_lt hr))
    have eq : (A.filter fun i => D.first i < n+1) = S ∪ B := by
      ext i
      simp only [S,B,Finset.mem_union,Finset.mem_filter]
      have : D.first i < n+1 ↔ D.first i < n ∨ D.first i = n := by omega
      tauto
    have dis : Disjoint S B := Finset.disjoint_left.mpr fun i hi hj =>
      (Finset.mem_filter.mp hi).2.ne (Finset.mem_filter.mp hj).2
    have hs : B ⊆ newAt D n := fun i hi =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    have hf : fits D n (front D n S ∪ B) := by
      intro X hx
      obtain ⟨i,hi,hit⟩ := h n (by omega) X hx
      obtain ⟨hl,hr⟩ := D.valid n X hx i hit
      refine ⟨i, Finset.mem_union.mpr ?_,hit⟩
      rcases hl.eq_or_lt with he|hlt
      · exact Or.inr (Finset.mem_filter.mpr ⟨hi,he⟩)
      exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hi,hlt⟩,hr⟩)
    have step : (front D (n+1) (S ∪ B),k+B.card) ∈ (table D n).biUnion (extend D n) := by
      refine Finset.mem_biUnion.mpr ⟨_,hk', Finset.mem_image.mpr ⟨B,
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hf⟩,?_⟩⟩
      exact Prod.ext (expire D n S B) rfl
    obtain ⟨l,hl,ht⟩ := keep_min _ step
    rw [eq,Finset.card_union_of_disjoint dis,table]
    exact ⟨l,hl.trans (Nat.add_le_add_right hk _),ht⟩

theorem sweep (n budget : ℕ) :
    (∃ a ∈ table D n, a.2 ≤ budget) ↔ ∃ A, covers D n A ∧ A.card ≤ budget := by
  constructor
  · rintro ⟨a,ha,hb⟩
    obtain ⟨A,_,hc,_,hk⟩ := sound D n a ha
    exact ⟨A,hc,hk ▸ hb⟩
  · rintro ⟨A,hc,hb⟩
    obtain ⟨k,hk,ht⟩ := complete D n A hc
    exact ⟨_,ht,hk.trans ((Finset.card_filter_le _ _).trans hb)⟩

theorem states (n : ℕ) :
    (table D n).card ≤ 2^((Finset.univ.filter fun i : C =>
      D.first i < n ∧ n ≤ D.last i).card) := by
  let L := Finset.univ.filter fun i : C => D.first i < n ∧ n ≤ D.last i
  have inj : Set.InjOn Prod.fst (↑(table D n) : Set (Entry C)) := by
    rintro ⟨S,k⟩ hk ⟨T,l⟩ hl he
    change S = T at he
    subst T
    cases n with
    | zero => simp only [table,Finset.mem_coe,Finset.mem_singleton] at hk hl
              exact hk.trans hl.symm
    | succ n => exact Prod.ext rfl (unique_cost ((table D n).biUnion (extend D n)) hk hl)
  have sub : (table D n).image Prod.fst ⊆ L.powerset := by
    intro S hs
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨A,hA,_,hf,_⟩ := sound D n a ha
    rw [hf]
    apply Finset.mem_powerset.mpr
    intro i hi
    obtain ⟨hi,hl⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hA i hi,hl⟩
  simpa only [Finset.card_image_of_injOn inj,Finset.card_powerset] using Finset.card_le_card sub
end SmallCover.Draft.Sweep
