import SmallCover.Draft.AuxiliaryJobs

/-! Lemma 12 as budget equivalences and implications for every natural number. These express both local equalities and all three global inequalities without a convention for the minimum of an empty set. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} [Fintype E] {H : E → Class → V} {A : Finset Class} {ε : ℝ}
def budgetVC (H : E → Class → V) (A : Finset Class) (n : ℕ) :=
  ∃ S : Finset (Vertex A V), HitsAll H S ∧ S.card ≤ n

theorem Jobs.enlarge_side {P D : Set Space} {s t : ℝ} {n : ℕ}
    (jobs : Jobs P D s n) (h : s ≤ t) : Jobs P D t n := by
  obtain ⟨O,ct,ho,cv⟩ := jobs
  refine ⟨O,ct,?_,cv⟩
  intro K hk
  obtain ⟨a,U,o,c,p,b,e⟩ := ho _ hk
  exact ⟨a,U,o,c,p,fun x hx j => ⟨(b hx j).1,by linarith [(b hx j).2]⟩,e⟩

variable (R : Realization H A ε) (h : RangeOK A ε)
include h
omit [Fintype E] in
theorem selected_cover {n : ℕ} (v : budgetVC H A n) :
    ∃ O : Finset (Set Space), O.card ≤ n ∧ (∀ K ∈ O, Good R.solid 1 K) ∧
      ∀ e, R.body (.inl e) ⊆ covered O := by
  obtain ⟨S,cv,ct⟩ := v
  let O := (S.image R.vertexJob).filter (Good R.solid 1)
  refine ⟨O,(Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ct),
    fun _ hk => (Finset.mem_filter.mp hk).2,?_⟩
  intro e x hx
  obtain ⟨c,hc⟩ := cv e
  obtain ⟨g,s⟩ := selected_stem R h e c
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hc,g⟩,s hx⟩

theorem auxiliary_upper {n : ℕ} (v : budgetVC H A n) :
    Jobs R.solid R.localDemand 1 n ∧ Jobs R.solid R.solid 1 (n+3*A.card) := by
  obtain ⟨O,ct,ho,stem⟩ := selected_cover R h v
  refine ⟨⟨O,ct,ho,(stem_only R h).trans (iUnion_subset stem)⟩,?_⟩
  let J := (Finset.univ : Finset (↥A × Fin 3))
  let B := (J.image R.extraJob).filter (Good R.solid 1)
  have bc : B.card ≤ 3*A.card := (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (by simp [J,mul_comm]))
  refine ⟨O ∪ B,(Finset.card_union_le _ _).trans (Nat.add_le_add ct bc),?_,?_⟩
  · intro K hK
    exact (Finset.mem_union.mp hK).elim (ho _) (fun g => (Finset.mem_filter.mp g).2)
  · intro x hx
    obtain ⟨w,hw⟩ := mem_iUnion.mp hx
    rcases w with e|⟨e,c,d,l⟩
    · exact covered_mono Finset.subset_union_left (stem e hw)
    obtain ⟨g,s⟩ := remote_stage R h e c d
    have inB : R.extraJob (c,d) ∈ B :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),g⟩
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_union_right O inB,s l hw⟩

theorem local_optimum (na : A.Nonempty) (n : ℕ) :
    (Jobs R.solid R.localDemand 1 n ↔ budgetVC H A n) ∧
    (Jobs R.solid R.localDemand (1+ε) n ↔ budgetVC H A n) := by
  have lo : Jobs R.solid R.localDemand (1+ε) n → budgetVC H A n :=
    recover_vertices R h.hp h.he na (local_tip R h)
  have hi : budgetVC H A n → Jobs R.solid R.localDemand 1 n := fun v => (auxiliary_upper R h v).1
  exact ⟨⟨fun j => lo (j.enlarge_side (by linarith [h.hp])),hi⟩,
    ⟨lo,fun v => (hi v).enlarge_side (by linarith [h.hp])⟩⟩

theorem global_optimum (na : A.Nonempty) (n : ℕ) :
    (Jobs R.solid R.solid (1+ε) n → budgetVC H A n) ∧
    (Jobs R.solid R.solid 1 n → Jobs R.solid R.solid (1+ε) n) ∧
    (budgetVC H A n → Jobs R.solid R.solid 1 (n+3*A.card)) :=
  ⟨recover_vertices R h.hp h.he na (fun e => interior_subset (R.tip_in_solid e)),
    fun j => j.enlarge_side (by linarith [h.hp]),fun v => (auxiliary_upper R h v).2⟩

end SmallCover.Draft.Stars
