import SmallCover.Draft.ExampleCut

/-! Three witnesses for the cut frame. The obstruction uses only
preconnectedness of each piece and a bound on its horizontal extent. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

namespace Frame


def scaleMap := dilation (show (0:ℝ) < (↑(160:ℤ):ℝ)⁻¹ by norm_num)

theorem physical_cut :
    cut (unitImage 160 before) (unitImage 160 trench) = unitImage 160 after := by
  change closure (interior (scaleMap '' before) ∩ (scaleMap '' trench)ᶜ) = scaleMap '' after
  rw [← scaleMap.image_interior,← image_compl_eq scaleMap.bijective,
    ← image_inter scaleMap.injective,← scaleMap.image_closure]
  exact congrArg (fun s => scaleMap '' s) frame_cut

theorem ends : (0,0) ∈ after ∧ (320,0) ∈ after ∧ (120,140) ∈ after := by
  norm_num [after,base,floorStrip,postL,postR,roof,mem_bar]

theorem left_separated {S : Set Plane} (conn : IsPreconnected S)
    (sub : S ⊆ after) (left : ∀ p ∈ S, p.1 ≤ 160)
    (a : (0,0) ∈ S) (c : (120,140) ∈ S) : False := by
  let U := {p : Plane | p.1 < 68} ∪ {p : Plane | p.2 < 80}
  let V := {p : Plane | 68 < p.1} ∩ {p : Plane | 80 < p.2}
  have ou : IsOpen U := (isOpen_lt continuous_fst continuous_const).union
    (isOpen_lt continuous_snd continuous_const)
  have ov : IsOpen V := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_const continuous_snd)
  have sp : S ⊆ U ∪ V := by
    intro p hp
    have w := sub hp
    have l := left p hp
    simp only [after,base,floorStrip,postL,postR,roof,mem_union,mem_bar] at w
    push_cast at w
    rcases w with (((g|g)|g)|g)|g
    · exact .inl (.inr (show p.2 < 80 by linarith))
    · exact .inl (.inl (show p.1 < 68 by linarith))
    · exfalso; linarith
    · exact .inl (.inl (show p.1 < 68 by linarith))
    · exact .inr ⟨show 68 < p.1 by linarith,show 80 < p.2 by linarith⟩
  obtain ⟨p,_,u,v⟩ := conn U V ou ov sp ⟨_,a,by norm_num [U]⟩ ⟨_,c,by norm_num [V]⟩
  change p.1 < 68 ∨ p.2 < 80 at u
  change 68 < p.1 ∧ 80 < p.2 at v
  exact u.elim (fun h => lt_asymm h v.1) (fun h => lt_asymm h v.2)

theorem width_test {a b u : Plane} (x : Sq 1 u (scaleMap a)) (y : Sq 1 u (scaleMap b)) :
    b.1 ≤ a.1 + 160 := by
  have l := x.1
  have r := y.2.1
  norm_num [scaleMap,dilation] at l r
  linarith

theorem two_required {K : ℕ} (g : HasBoxes 1 (unitImage 160 after) K) : 2 ≤ K := by
  obtain ⟨u,h⟩ := g
  obtain ⟨i,a⟩ := h (scaleMap (0,0)) (mem_image_of_mem _ ends.1)
  obtain ⟨j,b⟩ := h (scaleMap (320,0)) (mem_image_of_mem _ ends.2.1)
  have ne : i ≠ j := by
    rintro rfl
    have := width_test (a:=(0,0)) (b:=(320,0)) a b
    norm_num at this
  omega

theorem three_required {K : ℕ} (g : jobs 1 (unitImage 160 after) K) : 3 ≤ K := by
  obtain ⟨f,h,hf⟩ := g
  have covered (p : Plane) (hp : p ∈ after) : ∃ i, scaleMap p ∈ f i :=
    mem_iUnion.mp (h.symm ▸ (show scaleMap p ∈ unitImage 160 after from mem_image_of_mem _ hp))
  obtain ⟨i,a⟩ := covered _ ends.1
  obtain ⟨j,b⟩ := covered _ ends.2.1
  obtain ⟨k,c⟩ := covered _ ends.2.2
  have gap (s : Fin K) (p q : Plane) (x : scaleMap p ∈ f s) (y : scaleMap q ∈ f s) :
      q.1 ≤ p.1 + 160 := by
    obtain ⟨_,_,fit⟩ := hf s
    exact width_test (fit _ x) (fit _ y)
  have ne : i ≠ j := by
    rintro rfl
    have := gap i _ _ a b
    norm_num at this
  have ne' : k ≠ j := by
    rintro rfl
    have := gap k _ _ c b
    norm_num at this
  have ne'' : i ≠ k := by
    rintro rfl
    have conn : IsConnected (f i) := by
      have w := (hf i).1
      exact w.2 ▸ w.1.closure
    have sub : scaleMap ⁻¹' (f i) ⊆ after := by
      intro p hp
      have x : scaleMap p ∈ unitImage 160 after := h ▸ (show scaleMap p ∈ ⋃ t, f t from
        mem_iUnion.mpr ⟨i,hp⟩)
      change scaleMap p ∈ scaleMap '' after at x
      obtain ⟨q,w,e⟩ := x
      exact scaleMap.injective e ▸ w
    exact left_separated (scaleMap.isPreconnected_preimage.mpr conn.2) sub
      (fun p hp => by simpa only [zero_add] using gap i _ p a hp) a c
  omega

end Frame
end SmallCover.Draft.Mesh
