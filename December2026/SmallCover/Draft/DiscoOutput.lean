import SmallCover.Draft.TilePayment
import SmallCover.Draft.FiniteWindows

/-! Decoding a disconnected record gives a finite union of complete components of a single window. A minimum record has a private demand point away from all grid lines, so no selected job is empty. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
variable {q N : ℕ} {X : Set (Pt 2)} {R : Finset (Placement N q)} {δ : ℝ}

def bundle (X : Set (Pt 2)) (N q : ℕ) (c : Placement N q) :=
  closure (interior X ∩ win q (window (N:=N) (q:=q) c))

def disco (X : Set (Pt 2)) (l : ℝ) (A : Set (Pt 2)) :=
  (∃ u, A ⊆ box u l) ∧ ∃ I : Finset (Set (Pt 2)), I.Nonempty ∧
    (∀ B ∈ I, Good X l B) ∧ A = covered I

theorem disco_ok {l : ℝ} {A : Set (Pt 2)} (d : disco X l A) (cl : IsClosed X) :
    IsClosed A ∧ A ⊆ X := by
  obtain ⟨_,I,_,g,rfl⟩ := d
  exact ⟨isClosed_biUnion_finset fun i h => good_closed (g i h),
    iUnion₂_subset fun i h => good_inside (g i h) cl⟩

theorem in_window {x : Pt 2} (o : x ∈ off 2) (c : Placement N q) (g : x ∈ square N q c) :
    x ∈ win q (window (N:=N) (q:=q) c) := by
  let z := window (N:=N) (q:=q) c
  intro i
  have m : (z i:ℝ) ≤ x i ∧ x i ≤ z i+((q:ℝ)+1) := g i
  have b : (⌊x i⌋:ℤ) < z i + q + 1 := by
    apply Int.cast_lt (R:=ℝ) |>.mp
    push_cast; linarith [o i]
  have l := Int.le_floor.mpr m.1
  have u : (⌊x i⌋:ℝ) + 1 ≤ z i + (q:ℝ) + 1 := by exact_mod_cast b
  exact ⟨lt_of_le_of_lt (Int.cast_le.mpr l) (o i),(Int.lt_floor_add_one _).trans_le u⟩

theorem bundle_box (X : Set (Pt 2)) (c : Placement N q) :
    bundle X N q c ⊆ square N q c := by
  apply closure_minimal _ (box_closed _ _)
  exact fun _ h i => ⟨((h.2 i).1).le,by rw [← add_assoc]; exact (h.2 i).2.le⟩

theorem bundle_cover (ok : fits X N q R) :
    closure (interior X ∩ pane N) ⊆ ⋃ i ∈ R, bundle X N q i := by
  have cl : IsClosed (⋃ i ∈ R, bundle X N q i) := isClosed_biUnion_finset fun _ _ => isClosed_closure
  apply closure_minimal _ cl
  apply (dense_off.open_subset_closure_inter (isOpen_interior.inter (pane_open N))).trans
  apply closure_minimal _ cl
  rintro x ⟨hx,offx⟩
  obtain ⟨c,hc,h⟩ := ok x (subset_closure hx)
  exact mem_iUnion₂.mpr ⟨c,hc,subset_closure ⟨hx.1,in_window offx c h⟩⟩

theorem bundle_used (ok : fits X N q R) (minR : ∀ V, fits X N q V → R.card ≤ V.card)
    (c : Placement N q) (hc : c ∈ R) :
    (interior X ∩ win q (window (N:=N) (q:=q) c)).Nonempty := by
  by_contra empty
  refine not_le.mpr (Finset.card_erase_lt_of_mem hc) (minR (R.erase c) ?_)
  intro x hx
  obtain ⟨i,hi,xi⟩ := mem_iUnion₂.mp (bundle_cover ok hx)
  refine ⟨i,Finset.mem_erase.mpr ⟨?_,hi⟩,bundle_box X i xi⟩
  rintro rfl
  rw [bundle,not_nonempty_iff_eq_empty.mp empty,closure_empty] at xi
  exact xi

theorem split_bundle (T : Cells X) (z : Index 2) (ne : (interior X ∩ win q z).Nonempty) :
    ∃ I : Finset (Set (Pt 2)), I.Nonempty ∧
      (∀ B ∈ I, Good X ((q:ℝ)+1) B) ∧ closure (interior X ∩ win q z) = covered I := by
  let I := (family_finite T q univ).toFinset.filter fun B =>
    ∃ x ∈ interior X ∩ win q z, B = region X q z x
  have each (x) (h : x ∈ interior X ∩ win q z) : region X q z x ∈ I := by
    exact Finset.mem_filter.mpr ⟨Set.Finite.mem_toFinset _ |>.mpr
      ⟨z,⟨x,mem_univ _,h.2⟩,x,h,rfl⟩,x,h,rfl⟩
  have g (B) (hb : B ∈ I) : Good X ((q:ℝ)+1) B :=
    piece_good ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hb).1)
  obtain ⟨x,hx⟩ := ne
  refine ⟨I,⟨_,each x hx⟩,g,Subset.antisymm ?_ ?_⟩
  · apply closure_minimal _ (isClosed_biUnion_finset fun i hi => good_closed (g i hi))
    exact fun y hy => mem_iUnion₂.mpr ⟨_,each y hy,subset_closure (mem_connectedComponentIn hy)⟩
  apply iUnion₂_subset
  intro B hb
  obtain ⟨y,_,rfl⟩ := (Finset.mem_filter.mp hb).2
  exact closure_mono (connectedComponentIn_subset _ _)

theorem undo_bundle (a : Pt 2) (hq : 0 < q) (lim : 1 ≤ δ*q)
    (T : Cells (zoom a hq '' X)) (c : Placement N q)
    (ne : (interior (zoom a hq '' X) ∩ win q (window (N:=N) (q:=q) c)).Nonempty) :
    disco X (1+δ) ((zoom a hq).symm '' bundle (zoom a hq '' X) N q c) := by
  obtain ⟨I,v,g,e⟩ := split_bundle T _ ne
  let f := (zoom a hq).symm
  let R := I.image (fun A => f '' A)
  refine ⟨⟨f (fun i => (window (N:=N) (q:=q) c i:ℝ)),?_⟩,R,v.image _,?_,?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact unzoom_box hq lim (bundle_box _ c hy)
  · intro A hA
    obtain ⟨B,m,rfl⟩ := Finset.mem_image.mp hA
    exact unzoom_good a hq lim (g B m)
  rw [bundle,e]
  simp only [covered,image_iUnion,R,Finset.set_biUnion_finset_image,f]

end SmallCover.Draft.Scheme
