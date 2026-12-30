import SmallCover.Draft.SlitCorners

/-! A straight, convex or reflex local chart admits a connected open
subset of the interior whose closure contains all nearby material. A
reflex chart uses two overlapping open rectangles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

open Metric
variable {r : ℝ} {P : Set Plane} {p : Plane}

def spanAt (x r : ℝ) := Ioo (x-r) (x+r)

theorem flank (x : ℝ) (i : Bool) (hr : 0 < r) :
    ∃ A : Set ℝ, IsOpen A ∧ IsConnected A ∧ A ⊆ spanAt x r ∧
      (∀ y ∈ A, halfAxis i x y) ∧
      ∀ y ∈ spanAt x r, halfAxis i x y → y ∈ closure A := by
  cases i
  · have a : x-r < x := by linarith
    refine ⟨Ioo (x-r) x,isOpen_Ioo,isConnected_Ioo a,
      Ioo_subset_Ioo le_rfl (by linarith),fun _ h => h.2.le,?_⟩
    intro y h u
    rw [closure_Ioo a.ne]
    exact ⟨h.1.le,u⟩
  · have a : x < x+r := by linarith
    refine ⟨Ioo x (x+r),isOpen_Ioo,isConnected_Ioo a,
      Ioo_subset_Ioo (by linarith) le_rfl,fun _ h => h.1.le,?_⟩
    intro y h u
    rw [closure_Ioo a.ne]
    exact ⟨u,h.2.le⟩

theorem nearby_sector (g : chart P p) :
    ∃ W T : Set Plane, W ∈ 𝓝 p ∧ IsConnected T ∧ T ⊆ interior P ∧ W ∩ P ⊆ closure T := by
  obtain ⟨i,j,c,h⟩ := g
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp h
  let X := spanAt p.1 r
  let Y := spanAt p.2 r
  have xo : IsOpen X := isOpen_Ioo
  have yo : IsOpen Y := isOpen_Ioo
  have xc : IsConnected X := isConnected_Ioo (by linarith)
  have yc : IsConnected Y := isConnected_Ioo (by linarith)
  have w : X ×ˢ Y ∈ 𝓝 p := (xo.prod yo).mem_nhds
    ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  obtain ⟨A,ao,ac,ax,ah,al⟩ := flank p.1 i hr
  obtain ⟨B,bo,bc,byy,bh,bl⟩ := flank p.2 j hr
  have eq (q : Plane) (x : q.1 ∈ X) (y : q.2 ∈ Y) :
      q ∈ P ↔ c.holds (halfAxis i p.1 q.1) (halfAxis j p.2 q.2) := by
    apply b
    rw [mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt]
    exact ⟨⟨by linarith [x.1],by linarith [x.2]⟩,by linarith [y.1],by linarith [y.2]⟩
  cases c with
  | vertical =>
    refine ⟨_,_,w,ac.prod yc,interior_maximal ?_ (ao.prod yo),?_⟩
    · rintro q ⟨x,y⟩
      exact (eq q (ax x) y).mpr (ah _ x)
    rw [closure_prod_eq]
    rintro q ⟨⟨x,y⟩,a⟩
    exact ⟨al _ x ((eq q x y).mp a),subset_closure y⟩
  | horizontal =>
    refine ⟨_,_,w,xc.prod bc,interior_maximal ?_ (xo.prod bo),?_⟩
    · rintro q ⟨x,y⟩
      exact (eq q x (byy y)).mpr (bh _ y)
    rw [closure_prod_eq]
    rintro q ⟨⟨x,y⟩,a⟩
    exact ⟨subset_closure x,bl _ y ((eq q x y).mp a)⟩
  | convex =>
    refine ⟨_,_,w,ac.prod bc,interior_maximal ?_ (ao.prod bo),?_⟩
    · rintro q ⟨x,y⟩
      exact (eq q (ax x) (byy y)).mpr ⟨ah _ x,bh _ y⟩
    rw [closure_prod_eq]
    rintro q ⟨⟨x,y⟩,a⟩
    obtain ⟨u,v⟩ := (eq q x y).mp a
    exact ⟨al _ x u,bl _ y v⟩
  | reflex =>
    obtain ⟨s,hs⟩ := ac.1
    obtain ⟨t,ht⟩ := bc.1
    have cc := IsConnected.union (s:=A ×ˢ Y) (t:=X ×ˢ B)
      ⟨(s,t),⟨hs,byy ht⟩,ax hs,ht⟩ (ac.prod yc) (xc.prod bc)
    refine ⟨_,_,w,cc,interior_maximal ?_ ((ao.prod yo).union (xo.prod bo)),?_⟩
    · rintro q (⟨x,y⟩|⟨x,y⟩)
      · exact (eq q (ax x) y).mpr (.inl (ah _ x))
      exact (eq q x (byy y)).mpr (.inr (bh _ y))
    rw [closure_union,closure_prod_eq,closure_prod_eq]
    rintro q ⟨⟨x,y⟩,a⟩
    rcases (eq q x y).mp a with u|v
    · exact .inl ⟨al _ x u,subset_closure y⟩
    exact .inr ⟨subset_closure x,bl _ y v⟩

end SmallCover.Draft.Mesh.Surgery

