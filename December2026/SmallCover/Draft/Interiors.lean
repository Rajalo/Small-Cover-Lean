import SmallCover.Draft.Thickening

/-! Connectivity of the interiors after expansion, including when
the unexpanded links meet only at a vertex. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
variable {K : ℕ} {F : Set Plane}

theorem scale_axis (hk : 0 < K) (x y : ℝ) :
    |8*(K:ℝ)*x - 8*(K:ℝ)*y| ≤ 1 ↔ |x-y| ≤ radius K := by
  have w : 0 < 8*(K:ℝ) := by positivity
  rw [← mul_sub,abs_mul,abs_of_pos w,radius,le_div_iff₀ w,mul_comm]

theorem scaled_iff (hk : 0 < K) (p : Plane) :
    p ∈ scaled K F ↔ ∃ x ∈ F,
    |p.1-8*(K:ℝ)*x.1| ≤ 1 ∧ |p.2-8*(K:ℝ)*x.2| ≤ 1 := by
  constructor
  · rintro ⟨u,⟨x,hx,a,b⟩,rfl⟩
    exact ⟨x,hx,(scale_axis hk ..).mpr a,(scale_axis hk ..).mpr b⟩
  · rintro ⟨x,hx,a,b⟩
    have w : 8*(K:ℝ) ≠ 0 := by positivity
    let u : Plane := (p.1/(8*K:ℝ),p.2/(8*K:ℝ))
    have h : 8*(K:ℝ)*u.1 = p.1 := mul_div_cancel₀ _ w
    have g : 8*(K:ℝ)*u.2 = p.2 := mul_div_cancel₀ _ w
    rw [← h] at a
    rw [← g] at b
    exact ⟨u,⟨x,hx,(scale_axis hk ..).mp a,(scale_axis hk ..).mp b⟩,Prod.ext h g⟩

def expandMap (K : ℕ) (v : Plane × Plane) : Plane :=
  (8*(K:ℝ)*v.1.1+v.2.1,8*(K:ℝ)*v.1.2+v.2.2)

def neighborhood (F : Set Plane) (K : ℕ) :=
  expandMap K '' (F ×ˢ (Ioo (-1:ℝ) 1 ×ˢ Ioo (-1:ℝ) 1))

theorem inside_scaled (hk : 0 < K) :
    neighborhood F K ⊆ interior (scaled K F) := by
  rintro _ ⟨⟨x,y⟩,⟨hx,hy⟩,rfl⟩
  let a := 8*(K:ℝ)*x.1
  let b := 8*(K:ℝ)*x.2
  have inc : (Ioo (a-1) (a+1) ×ˢ Ioo (b-1) (b+1)) ⊆ scaled K F := by
    intro p hp
    obtain ⟨⟨l,r⟩,u,v⟩ := hp
    rw [scaled_iff hk]
    refine ⟨x,hx,abs_le.mpr ?_,abs_le.mpr ?_⟩ <;> dsimp [a,b] at * <;> constructor <;> linarith
  apply interior_maximal inc (isOpen_Ioo.prod isOpen_Ioo)
  obtain ⟨⟨l,r⟩,u,v⟩ := hy
  simp only [mem_prod,mem_Ioo,expandMap,a,b]
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

theorem dense_inside (hk : 0 < K) :
    scaled K F ⊆ closure (neighborhood F K) := by
  intro p hp
  obtain ⟨x,hx,a,b⟩ := (scaled_iff hk p).mp hp
  have c : Continuous (expandMap K) := by unfold expandMap; fun_prop
  apply image_closure_subset_closure_image c
  rw [closure_prod_eq,closure_prod_eq,closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
  refine ⟨(x,(p.1-8*(K:ℝ)*x.1,p.2-8*(K:ℝ)*x.2)),⟨subset_closure hx,abs_le.mp a,abs_le.mp b⟩,?_⟩
  simp [expandMap]

theorem connected_interior (hk : 0 < K) (h : IsConnected F) :
    IsConnected (interior (scaled K F)) := by
  have c : Continuous (expandMap K) := by unfold expandMap; fun_prop
  have j := isConnected_Ioo (by norm_num : (-1:ℝ) < 1)
  have g : IsConnected (neighborhood F K) :=
    (h.prod (j.prod j)).image _ c.continuousOn
  exact g.subset_closure (inside_scaled hk) (interior_subset.trans (dense_inside hk))

theorem scaled_union (hk : 0 < K) {I : Type} (f : I → Set Plane) :
    scaled K (⋃ i, f i) = ⋃ i, scaled K (f i) := by
  ext p
  simp only [mem_iUnion,scaled_iff hk]
  constructor
  · rintro ⟨x,⟨i,hx⟩,a,b⟩
    exact ⟨i,x,hx,a,b⟩
  · rintro ⟨i,x,hx,a,b⟩
    exact ⟨x,⟨i,hx⟩,a,b⟩
end SmallCover.Draft.Mesh
