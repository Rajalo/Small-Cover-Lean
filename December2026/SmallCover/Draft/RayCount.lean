import SmallCover.Draft.Windows

/-! Counting transverse intersections on a half-line. The induction removes the nearest crossing and advances to a sample immediately above it. No generic position assumption is made away from this line. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set
variable {E : Type} [TopologicalSpace E] {n : ℕ}
  {P : Set E} {L : ℝ → E} {A : Fin n → Set E}

theorem same_side {U : Set E} (pc : IsPreconnected U) (free : ∀ x ∈ U, x ∉ frontier P)
    {x y : E} (hx : x ∈ U) (hy : y ∈ U) : x ∈ interior P ↔ y ∈ interior P := by
  have sub : U ⊆ interior P ∪ (closure P)ᶜ := fun z hz =>
    or_iff_not_imp_left.mpr fun a b => free z hz ⟨b,a⟩
  have g (u v : E) (hu : u ∈ U) (hv : v ∈ U) (h : u ∈ interior P) : v ∈ interior P := by
    rcases sub hv with l|r
    · exact l
    obtain ⟨z,_,e,k⟩ := pc _ _ isOpen_interior isClosed_closure.isOpen_compl sub ⟨u,hu,h⟩ ⟨v,hv,r⟩
    exact (k (subset_closure (interior_subset e))).elim
  exact ⟨g x y hx hy,g y x hy hx⟩

def ahead (L : ℝ → E) (A : Fin n → Set E) (a : ℝ) :=
  Finset.univ.filter fun i => ∃ b, a < b ∧ L b ∈ A i

def switches (P : Set E) (L : ℝ → E) (A : Fin n → Set E) :=
  ∀ i v, L v ∈ A i → ∀ a < v, ∃ l r, a < l ∧ l < v ∧ v < r ∧
    (L l ∈ interior P ↔ L r ∉ interior P) ∧
    ∀ j y, v ≤ y → y ≤ r → L y ∈ A j → j = i ∧ y = v

theorem along (cl : Continuous L) (mesh : ∀ x, x ∈ frontier P ↔ ∃ i, x ∈ A i)
    {a b : ℝ} (free : ∀ t ∈ Icc a b, ∀ j, L t ∉ A j) (le : a ≤ b) :
    L a ∈ interior P ↔ L b ∈ interior P := by
  apply same_side (isPreconnected_Icc.image L cl.continuousOn) _
    (mem_image_of_mem _ (left_mem_Icc.mpr le)) (mem_image_of_mem _ (right_mem_Icc.mpr le))
  rintro _ ⟨t,ht,rfl⟩ e
  obtain ⟨i,hi⟩ := (mesh _).mp e
  exact free _ ht _ hi

theorem parity_of_switches (cl : Continuous L)
    (mesh : ∀ x, x ∈ frontier P ↔ ∃ i, x ∈ A i)
    (far : ∀ a, ∃ b ≥ a, L b ∉ P)
    (unique : ∀ i u v, L u ∈ A i → L v ∈ A i → u = v)
    (flip : switches P L A) (a : ℝ) (off : L a ∉ frontier P) :
    (ahead L A a).card % 2 = 1 ↔ L a ∈ interior P := by
  suffices work : ∀ k : ℕ, ∀ a, L a ∉ frontier P → (ahead L A a).card = k →
      (k % 2 = 1 ↔ L a ∈ interior P) from work _ a off rfl
  intro k
  induction k with
  | zero =>
    intro z h e
    obtain ⟨b,le,hb⟩ := far z
    have free (t) (ht : t ∈ Icc z b) (j) (m : L t ∈ A j) : False := by
      rcases ht.1.eq_or_lt with rfl | lt
      · exact h ((mesh _).mpr ⟨j,m⟩)
      have w : j ∈ ahead L A z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,t,lt,m⟩
      have := Finset.card_pos.mpr ⟨j,w⟩
      omega
    exact iff_of_false (by decide) fun m => hb (interior_subset ((along cl mesh free le).mp m))
  | succ k ih =>
    intro z h e
    let S := ahead L A z
    have ne : S.Nonempty := Finset.card_pos.mp (by change 0 < (ahead L A z).card; omega)
    choose y hy g using fun i : ↥S => (Finset.mem_filter.mp i.property).2
    obtain ⟨j,_,least⟩ := Finset.exists_min_image S.attach y (by simpa using ne)
    have low (b) (hz : z < b) (i) (m : L b ∈ A i) : y j ≤ b := by
      let u : ↥S := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,hz,m⟩⟩
      exact (least u (Finset.mem_attach _ _)).trans_eq (unique i _ _ (g u) m)
    obtain ⟨l,r,zl,lv,vr,toggle,stop⟩ := flip _ _ (g j) z (hy j)
    have clear (b) (hb : b ∈ Icc z l) (i) (m : L b ∈ A i) : False := by
      rcases hb.1.eq_or_lt with rfl|lt
      · exact h ((mesh _).mpr ⟨i,m⟩)
      exact (not_lt_of_ge (low b lt i m)) (hb.2.trans_lt lv)
    have out : L r ∉ frontier P := by
      intro bad
      obtain ⟨i,m⟩ := (mesh _).mp bad
      exact vr.ne (stop i r vr.le le_rfl m).2.symm
    have eq : ahead L A r = S.erase j.val := by
      ext i
      rw [Finset.mem_erase]
      constructor
      · intro u
        obtain ⟨w,b,rb,m⟩ := Finset.mem_filter.mp u
        refine ⟨?_,Finset.mem_filter.mpr ⟨w,b,lt_trans (hy j) (lt_trans vr rb),m⟩⟩
        rintro rfl
        exact (lt_trans vr rb).ne (unique _ _ _ (g j) m)
      rintro ⟨d,u⟩
      obtain ⟨w,b,zb,m⟩ := Finset.mem_filter.mp u
      exact Finset.mem_filter.mpr ⟨w,b,lt_of_not_ge (fun br => d (stop i b (low b zb i m) br m).1),m⟩
    have card : (ahead L A r).card = k := by
      rw [eq,Finset.card_erase_of_mem j.property]
      change (ahead L A z).card - 1 = k
      omega
    rw [along cl mesh clear zl.le,toggle,← ih r out card]
    omega

end SmallCover.Draft.Ray
