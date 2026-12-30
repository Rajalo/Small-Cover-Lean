import SmallCover.Draft.Clearance

/-! Actual closed sup-norm tubes. The input is a straight embedding. The output is a single rational radius, strict tip isolation, the contact model, and the enclosing box. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric Node Grid
variable {E V : Type} [Fintype E] {H : E → Class → V} {A : Finset Class}
  {ε : ℝ} {p : Node E V → Space}

theorem rational_tubes (em : Embedded H A ε p) (hp : 0 < ε) :
    ∃ t : ℚ, 0 < t ∧ (t:ℝ) < ε/100 ∧ ∃ R : Realization H A ε,
      R.pos = p ∧ (∀ i, R.body i = cthickening (t:ℝ) (axis H p i)) ∧
        ∀ e i, R.pos (.tip e) ∈ R.body i → i = .inl e := by
  choose a ha ca using fun k : Wire E A × Wire E A => joint_clearance em hp k.1 k.2
  choose b hb cb using fun k : E × Wire E A => tip_clearance em k.1 k.2
  obtain ⟨r,hr,hr',h₁⟩ := uniform_cut a ha (by positivity : 0 < ε/100)
  obtain ⟨s,hs,hs',h₂⟩ := uniform_cut b hb hr
  obtain ⟨t,ht,ht'⟩ := exists_rat_btwn hs
  have tl := ht'.trans_le hs'
  have cap := tl.trans_le hr'
  let B (w : Wire E A) := cthickening (t:ℝ) (axis H p w)
  have endIn (w) (u) (e : onWire H w u) : p u ∈ interior (B w) := by
    apply thickening_subset_interior_cthickening
    apply self_subset_thickening ht
    rcases e with rfl|rfl
    · exact left_mem_segment ℝ _ _
    · exact right_mem_segment ℝ _ _
  have ne (w) : (interior (B w)).Nonempty := ⟨_,endIn w _ (.inl rfl)⟩
  have cv (w) : Convex ℝ (B w) := (convex_segment _ _).cthickening _
  have reg (w) : closure (interior (B w)) = B w :=
    ((cv w).closure_interior_eq_closure_of_nonempty_interior (ne w)).trans
      isClosed_cthickening.closure_eq
  have thin (w) (x) (hx : x ∈ B w) : ∃ y ∈ axis H p w, near (ε/100) x y := by
    obtain ⟨y,hy,e⟩ := mem_thickening_iff.mp
      (cthickening_subset_thickening' (ht.trans cap) cap _ hx)
    exact ⟨y,hy,dist_near e.le⟩
  let R : Realization H A ε :=
    ⟨p,B,em.perturb,reg,fun w => (cv w).interior.isConnected (ne w),endIn,thin,
     fun i j x hi hj e => ca (i,j) t (tl.trans_le (h₁ _)) e x ⟨hi,hj⟩⟩
  exact ⟨t,by exact_mod_cast ht,cap,R,rfl,fun _ => rfl,fun e i g =>
    Classical.byContradiction fun eq => cb (e,i) t (ht'.trans_le (h₂ _)) eq g⟩

theorem solid_regular (R : Realization H A ε) :
    closure (interior R.solid) = R.solid := by
  refine Subset.antisymm (closure_minimal interior_subset (isClosed_iUnion_of_finite R.closed)) ?_
  exact iUnion_subset fun i => (R.regular i).symm.subset.trans
    (closure_mono (interior_mono (subset_iUnion R.body i)))

omit [Fintype E] in
theorem nominal_extent (h : RangeOK A ε) (w : Wire E A) {u : Node E V} (hu : onWire H w u)
    (j : Fin 3) : nominal ε u j ∈ Icc (-5/8:ℝ) (9/8) := by
  cases u with
  | turn e c i =>
    have m := h.bound _ (turn_class (H:=H) (e:=e) (j:=i) (w:=w) hu) j
    rw [le_div_iff₀ (by linarith [h.hp] : 0 < 8*ε)] at m
    have b := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (c j)) h.hp.le
    simp only [nominal,start,mem_Icc]
    split_ifs <;> constructor <;> linarith [h.hp,h.he]
  | remote c d => simp only [nominal,mem_Icc]; split <;> norm_num
  | _ => norm_num [nominal]

omit [Fintype E] in
theorem solid_box (R : Realization H A ε) (h : RangeOK A ε) :
    R.solid ⊆ Cube (fun _ => -5/8-2*(ε/100)) 2 := by
  intro x hx j
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  obtain ⟨l,u⟩ := tube_range R (w:=w) (j:=j)
    (nominal_extent (H:=H) h w (.inl rfl) j) (nominal_extent (H:=H) h w (.inr rfl) j) hw
  exact ⟨l,by linarith [h.he]⟩

end SmallCover.Draft.Stars
