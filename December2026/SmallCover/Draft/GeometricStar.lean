import SmallCover.Draft.WireGeometry

/-! Lemma 11 and the lower bound of Lemma 12. One common vertex is chosen in the finite class set, even for a job with only one tip. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} [Fintype E] {H : E → Class → V} {A : Finset Class} {ε : ℝ}
def Realization.touched (R : Realization H A ε) (K : Set Space) := {e | R.pos (tip e) ∈ K}
def Realization.visible (R : Realization H A ε) (o : Space) (u : Node E V) :=
  ∃ w, R.tubes.inView o (1+ε) w u

theorem geometric_star (R : Realization H A ε) (hp : 0 < ε) (he : ε ≤ 1/16)
    (na : A.Nonempty) {K : Set Space} (hc : IsPreconnected K) (sub : K ⊆ R.solid)
    {o : Space} (fit : K ⊆ Cube o (1+ε)) (ne : (R.touched K).Nonempty) :
    ∃ c ∈ A, ∃ v, ∀ e ∈ R.touched K, H e c = v := by
  let seen := R.visible o
  let ends := R.tubes.inView o (1+ε)
  obtain ⟨a,ha⟩ := ne
  have endTip (e) (h : e ∈ R.touched K) : ends (.inl e) (tip e) :=
    ⟨.inl rfl,near_enlarge (show R.pos (tip e) ∈ Cube o (1+ε) from fit h)
      (show near (ε/100) (R.pos (tip e)) (R.pos (tip e)) from fun i => by simp; positivity)⟩
  have bounds (u) (h : seen u) (j : Fin 3) :
      o j-ε/100 ≤ nominal ε u j + ε/100 ∧
      nominal ε u j-ε/100 ≤ o j+(1+ε)+ε/100 := by
    obtain ⟨_,_,hu⟩ := h
    have hv : R.pos u ∈ enlarge o (1+ε) (ε/100) := hu
    constructor <;> linarith [abs_le.mp (R.close u j), hv j]
  have remoteOut (c) (d) : ¬ seen (remote c d) := by
    intro h
    have h₁ := (bounds (tip a) ⟨_,endTip a ha⟩ (succAxis d)).1
    have h₂ := (bounds _ h (succAxis d)).2
    simp [nominal] at h₁ h₂
    linarith [exclude_remote he]
  obtain ⟨t,ht⟩ := single_class seen hp (fun j => o j-ε/100) (fun j => o j+(1+ε)+ε/100)
    (by intro; dsimp; linarith)
    (fun _ _ d h => by simpa [nominal] using (bounds _ h d).1)
    (fun _ _ d h => by simpa [nominal] using (bounds _ h d).2)
  have chooseClass : ∃ c ∈ A, ∀ e k, through seen e k 8 → k = c := by
    by_cases h : t ∈ A
    · exact ⟨t,h,ht⟩
    obtain ⟨c,hc'⟩ := na
    refine ⟨c,hc',?_⟩
    intro e k hk
    obtain ⟨w,hw,_⟩ := hk 1 le_rfl (by decide)
    exact (h (ht e k hk ▸ turn_class (H:=H) (w:=w) hw)).elim
  obtain ⟨c,hca,unique⟩ := chooseClass
  let L := color H seen c (H a c)
  have inv (w) (u v) (hu : ends w u) (hv : ends w v) : L u = L v := by
    have su : seen u := ⟨w,hu⟩
    have sv : seen v := ⟨w,hv⟩
    rcases hu.1 with rfl|rfl <;> rcases hv.1 with rfl|rfl
    · rfl
    · exact invariant H seen c _ remoteOut unique (wire_step H w) sv
    · exact (invariant H seen c _ remoteOut unique (wire_step H w) su).symm
    · rfl
  refine ⟨c,hca,H a c,?_⟩
  intro e h
  exact propagate hc R.body R.closed sub ends (R.tubes.visible_contact fit) L inv
    (i:=.inl e) (j:=.inl a) ⟨_,h,interior_subset (R.tip_in e)⟩
    ⟨_,ha,interior_subset (R.tip_in a)⟩ (endTip e h) (endTip a ha)

abbrev Vertex (A : Finset Class) (V : Type) := ↥A × V
def HitsAll (H : E → Class → V) (S : Finset (Vertex A V)) :=
  ∀ e, ∃ c : ↥A, (c,H e c) ∈ S
def Jobs (P D : Set Space) (s : ℝ) (n : ℕ) :=
  ∃ O : Finset (Set Space), O.card ≤ n ∧ (∀ K ∈ O, Good P s K) ∧ D ⊆ covered O

theorem recover_vertices (R : Realization H A ε) (hp : 0 < ε) (he : ε ≤ 1/16)
    (na : A.Nonempty) {D : Set Space} (all : ∀ e, R.pos (tip e) ∈ D)
    {n : ℕ} (jobs : Jobs R.solid D (1+ε) n) :
    ∃ S : Finset (Vertex A V), HitsAll H S ∧ S.card ≤ n := by
  obtain ⟨O,ct,ho,cv⟩ := jobs
  let J := O.filter (fun K => (R.touched K).Nonempty)
  have cl : IsClosed R.solid := isClosed_iUnion_of_finite R.closed
  have one (K : ↥J) : ∃ p : Vertex A V, ∀ e ∈ R.touched K.val, H e p.1 = p.2 := by
    obtain ⟨ho',ne⟩ := Finset.mem_filter.mp K.property
    obtain ⟨o,U,_,conn,sub,fit,eq⟩ := ho K.val ho'
    have hc : IsPreconnected K.val := eq.symm ▸ conn.isPreconnected.closure
    have hs : K.val ⊆ R.solid := eq.symm ▸ closure_minimal (sub.trans interior_subset) cl
    have hb : K.val ⊆ Cube o (1+ε) := eq.symm ▸ closure_minimal fit (box_closed _ _)
    obtain ⟨c,ha,v,hv⟩ := geometric_star R hp he na hc hs hb ne
    exact ⟨(⟨c,ha⟩,v),hv⟩
  choose p g using one
  refine ⟨J.attach.image p,?_,Finset.card_image_le.trans ?_⟩
  · intro e
    obtain ⟨K,hK,he'⟩ := mem_iUnion₂.mp (cv (all e))
    let j : ↥J := ⟨K,Finset.mem_filter.mpr ⟨hK,e,he'⟩⟩
    exact ⟨(p j).1,Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,Prod.ext rfl (g j e he').symm⟩⟩
  · rw [Finset.card_attach]
    exact (Finset.card_filter_le _ _).trans ct

end SmallCover.Draft.Stars
