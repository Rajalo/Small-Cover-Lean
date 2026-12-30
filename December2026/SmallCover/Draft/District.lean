import SmallCover.Draft.FiniteWindows

/-! Lemma 32. Connected local witnesses, rank, rounding and closure. Each index is a distinct closed candidate, including when several placements give the same set. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set Exchange Density
variable {P U : Set XY} {q : ℕ}
abbrev Local (P U : Set XY) (q : ℕ) := ↥(pieces P q U)
abbrev testSet (P U : Set XY) := (interior P ∩ U) ∩ off 2
def rows (P U : Set XY) (q : ℕ) [Fintype (Local P U q)] :=
  atPoint (fun i : Local P U q => i.val) '' testSet P U
variable [Fintype (Local P U q)]

theorem district_rank : rankAtMost (rows P U q) ((q+1)^2) := by
  rintro _ ⟨x,hx,rfl⟩
  let F := atPoint (fun i : Local P U q => i.val) x
  let e : Local P U q ↪ Set XY := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : F.map e ⊆ batch P q x := by
    intro A h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
    exact (piece_batch i.property ⟨hx.1.1,hx.2⟩ (Finset.mem_filter.mp hi).2).1
  exact (Finset.card_map e).symm.le.trans ((Finset.card_le_card sub).trans (batch_card _ _ _))

theorem district_witnesses :
    ∃ Y : Set XY, Y.Finite ∧ Y ⊆ testSet P U ∧
      rows P U q = atPoint (fun i : Local P U q => i.val) '' Y := by
  let f := atPoint (fun i : Local P U q => i.val)
  have h (r : ↥(rows P U q)) : ∃ x ∈ testSet P U, f x = r.val := r.property
  choose g hg using h
  refine ⟨range g,finite_range _,range_subset_iff.mpr (fun i => (hg i).1),?_⟩
  apply Subset.antisymm _ (image_mono (range_subset_iff.mpr fun i => (hg i).1))
  exact fun r hr => ⟨_,mem_range_self (f:=g) ⟨r,hr⟩,(hg ⟨r,hr⟩).2⟩

theorem district_cover (op : IsOpen U) (S : Finset (Local P U q)) :
    feasible (rows P U q) S ↔ closure (interior P ∩ U) ⊆ ⋃ i ∈ S, i.val := by
  change feasible (sigOf (fun (i : Local P U q) x => x ∈ i.val) '' testSet P U) S ↔ _
  rw [(witnesses _ _).2]
  constructor
  · intro h
    have cl : IsClosed (⋃ i ∈ S, i.val) := isClosed_biUnion_finset fun i _ => piece_closed i.property
    apply closure_minimal _ cl
    apply (dense_off.open_subset_closure_inter (isOpen_interior.inter op)).trans
    exact closure_minimal (fun x hx => by simpa only [mem_iUnion,exists_prop] using h x hx) cl
  · exact fun h _ hx => by simpa only [mem_iUnion,exists_prop] using (h (subset_closure hx.1))

/-- The local comparator pays only for jobs whose interiors meet the tile. -/
theorem district_round (op : IsOpen U) (O : Finset (Set XY))
    (old : ∀ A ∈ O, Good P q A) (cov : P ⊆ covered O) :
    ∃ S : Finset (Local P U q), feasible (rows P U q) S ∧
      S.card ≤ (O.filter fun A => (interior A ∩ U).Nonempty).card := by
  let J := O.filter fun A => (interior A ∩ U).Nonempty
  have job (A) (h : A ∈ J) : ∃ i : Local P U q, A ⊆ i.val := by
    obtain ⟨ha,hu⟩ := Finset.mem_filter.mp h
    obtain ⟨B,hb,hf⟩ := rounded_job (old A ha)
    obtain ⟨a,V,hv,_,hp,_,he⟩ := old A ha
    have vn : (V ∩ U).Nonempty := by
      obtain ⟨x,hx,hxu⟩ := hu
      have hx' := interior_subset hx
      rw [he] at hx'
      exact (mem_closure_iff.mp hx' U op hxu).mono (inter_comm U V).subset
    obtain ⟨x,⟨xv,xu⟩,xo⟩ := dense_off.inter_open_nonempty _ (hv.inter op) vn
    have xb := hf x (he.symm ▸ subset_closure xv) ⟨hp xv,xo⟩
    exact ⟨⟨B,(batch_piece ⟨hp xv,xo⟩ xu xb).1⟩,hb⟩
  choose f hf using job
  let S := J.attach.image fun j => f j.val j.property
  refine ⟨S,(district_cover op S).mpr ?_,Finset.card_image_le.trans (by simp [J])⟩
  apply closure_minimal _ (isClosed_biUnion_finset fun i _ => piece_closed i.property)
  intro x hx
  obtain ⟨A,hA,xa⟩ := mem_iUnion₂.mp (cov (interior_subset hx.1))
  have hj : A ∈ J := by
    refine Finset.mem_filter.mpr ⟨hA,?_⟩
    obtain ⟨_,V,hv,_,_,_,eq⟩ := old A hA
    rw [eq] at xa ⊢
    obtain ⟨p,pu,pv⟩ := mem_closure_iff.mp xa _ op hx.2
    exact ⟨p,interior_maximal subset_closure hv pv,pu⟩
  exact mem_iUnion₂.mpr ⟨f A hj,Finset.mem_image.mpr ⟨⟨A,hj⟩,Finset.mem_attach _ _,rfl⟩,hf A hj xa⟩

def district (N : ℕ) := {x : XY | ∀ i, 0 < x i ∧ x i < N}
theorem district_positions (M q : ℕ) :
    ∃ Z : Finset (Index 2), Z.card ≤ (M*q+q)^2 ∧
    ∀ z, (district (M*q) ∩ win q z).Nonempty → z ∈ Z := by
  let f (u : Fin 2 → Fin (M*q+q)) : Index 2 := fun i => (u i).val - (q : ℤ)
  refine ⟨Finset.univ.image f,Finset.card_image_le.trans (by simp [Fintype.card_fun]),?_⟩
  rintro z ⟨x,hx,h⟩
  have b (i : Fin 2) : 0 ≤ z i + (q:ℤ) ∧ z i < (M:ℤ)*q := by
    have l : (0:ℝ) < z i + (q:ℝ) + 1 := (hx i).1.trans (h i).2
    have u := (h i).1.trans (hx i).2
    have l' : 0 < z i + (q:ℤ) + 1 := by exact_mod_cast l
    exact ⟨by omega,by exact_mod_cast u⟩
  let u (i : Fin 2) : Fin (M*q+q) := ⟨(z i + q).toNat,by
    have := b i
    have e : ((M*q:ℕ):ℤ) = (M:ℤ)*q := by simp
    omega⟩
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,funext fun i => by
    have := b i
    simp only [f,u]
    omega⟩

end SmallCover.Draft.Grid
