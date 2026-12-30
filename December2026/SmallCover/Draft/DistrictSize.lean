import SmallCover.Draft.DecisionSearch

/-! Counting the actual database of a local connected problem by convex subdivision cells. This avoids an exponent depending on the rank. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set Exchange
variable {P U : Set XY} {q : ℕ}

theorem same_cell {B : Set XY} (cv : Convex ℝ B) (sub : B ⊆ interior P)
    {x y : XY} {z : Index 2} (hx : x ∈ B ∩ win q z) (hy : y ∈ B ∩ win q z) :
    region P q z x = region P q z y := by
  have c : Convex ℝ (win q z) := by
    intro u hu v hv a b ha hb e i
    exact convex_Ioo (𝕜:=ℝ) (z i:ℝ) (z i + (q:ℝ) + 1) (hu i) (hv i) ha hb e
  have t : B ∩ win q z ⊆ interior P ∩ win q z := fun _ h => ⟨sub h.1,h.2⟩
  have g := (cv.inter c).isPreconnected.subset_connectedComponentIn hx t hy
  exact congrArg closure (connectedComponentIn_eq g)

theorem label_bound {I : Type} [Fintype I] {Z : Finset (Index 2)}
    (T : Cells P) (x : I → XY) (g : I → Index 2)
    (hx : ∀ i, x i ∈ interior P) (hz : ∀ i, g i ∈ Z)
    (unique : ∀ i j, g i = g j → ∀ s ∈ T.S, x i ∈ s → x j ∈ s → i = j) :
    Fintype.card I ≤ T.S.card*Z.card := by
  choose a ha mem using fun i => T.covers (x i) (hx i)
  let f : I → ↥T.S × ↥Z := fun i => (⟨a i,ha i⟩,⟨g i,hz i⟩)
  have inj : Function.Injective f := by
    intro i j e
    have he : a i = a j := congrArg (fun p : ↥T.S × ↥Z => p.1.val) e
    exact unique i j (congrArg (fun p : ↥T.S × ↥Z => p.2.val) e) (a i) (ha i)
      (mem i) (by rw [he]; exact mem j)
  simpa using Fintype.card_le_of_injective f inj

theorem candidate_size (T : Cells P) (M q : ℕ) [Fintype (Local P (district (M*q)) q)] :
    Fintype.card (Local P (district (M*q)) q) ≤ T.S.card * (M*q+q)^2 := by
  obtain ⟨Z,sz,has⟩ := district_positions M q
  let C := Local P (district (M*q)) q
  have pick (i : C) : ∃ z ∈ Z, ∃ x ∈ interior P ∩ win q z, i.val = region P q z x := by
    obtain ⟨z,h,g⟩ := i.property
    exact ⟨z,has z h,g⟩
  choose z hz x hx eq using pick
  refine (label_bound T x z (fun i => (hx i).1) hz ?_).trans (Nat.mul_le_mul_left _ sz)
  intro i j e s hs hi hj
  apply Subtype.ext
  rw [eq i,eq j,e]
  exact same_cell (T.cells s hs).1 (T.cells s hs).2 ⟨hi,e ▸ (hx i).2⟩ ⟨hj,(hx j).2⟩

theorem voxel_member {i : Local P U q} {x y : XY} {k : Index 2} {B : Set XY}
    (cv : Convex ℝ B) (sub : B ⊆ interior P)
    (hx : x ∈ B ∩ win 0 k) (hy : y ∈ B ∩ win 0 k) (h : x ∈ i.val) : y ∈ i.val := by
  obtain ⟨z,_,u,_,e⟩ := i.property
  rw [e] at h ⊢
  have xo := (voxel_floor hx.2).2
  have xz := base_off_window xo h
  have yz := voxel_inside hx.2 xz hy.2
  rw [same_region ⟨sub hx.1,xo⟩ h,same_cell cv sub ⟨hx.1,xz⟩ ⟨hy.1,yz⟩]
  exact subset_closure (mem_connectedComponentIn ⟨sub hy.1,yz⟩)

theorem row_size (T : Cells P) (N q : ℕ) [Fintype (Local P (district N) q)] :
    (rows P (district N) q).ncard ≤ T.S.card * N^2 := by
  let C := Local P (district N) q
  let I := ↥(rows P (district N) q)
  have pick (i : I) : ∃ x ∈ testSet P (district N), atPoint (fun j : C => j.val) x = i.val :=
    i.property
  choose x hx eq using pick
  have vx (i) : x i ∈ win 0 (low (x i)) := by
    intro j
    exact ⟨(hx i).2 j,by simp [low]⟩
  let f (u : Fin 2 → Fin N) : Index 2 := fun i => (u i).val
  let W := Finset.univ.image f
  have hw (i) : low (x i) ∈ W := by
    have m (j) : 0 ≤ ⌊x i j⌋ ∧ ⌊x i j⌋ < (N:ℤ) :=
      ⟨Int.floor_nonneg.mpr ((hx i).1.2 j).1.le,
        Int.floor_lt.mpr (by simpa using ((hx i).1.2 j).2)⟩
    exact Finset.mem_image.mpr ⟨fun j => ⟨⌊x i j⌋.toNat,by have := m j; omega⟩,Finset.mem_univ _,
      funext fun j => Int.toNat_of_nonneg (m j).1⟩
  have wc : W.card ≤ N^2 := Finset.card_image_le.trans (by simp [Fintype.card_fun])
  letI : Fintype I := (Set.toFinite _).fintype
  rw [← Nat.card_coe_set_eq,Nat.card_eq_fintype_card]
  refine (label_bound T x (fun i => low (x i)) (fun i => (hx i).1.1) hw ?_).trans
    (Nat.mul_le_mul_left _ wc)
  intro i j e s hs hi hj
  change low (x i) = low (x j) at e
  have a : x i ∈ s ∩ win 0 (low (x j)) := ⟨hi,e ▸ vx i⟩
  have b : x j ∈ s ∩ win 0 (low (x j)) := ⟨hj,vx j⟩
  apply Subtype.ext
  rw [← eq i,← eq j]
  ext k
  simp only [atPoint,sigOf,Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨voxel_member (i:=k) (T.cells s hs).1 (T.cells s hs).2 a b,
    voxel_member (i:=k) (T.cells s hs).1 (T.cells s hs).2 b a⟩

end SmallCover.Draft.Grid
