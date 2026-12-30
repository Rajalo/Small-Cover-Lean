import SmallCover.Draft.Interiors

/-! Transfer of connected mesh realizations to regular closed planar
jobs. The existence of a connected mesh realization is a separate
hypothesis. The reverse implication applies to every enlargement. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set Gadgets
variable {m k K : ℕ} {D : ℤ} {G : ℤ → ℤ → Prop} {F : Set Plane}

def regularJob (P : Set Plane) :=
  IsConnected (interior P) ∧ closure (interior P) = P

def jobs (d : ℝ) (P : Set Plane) (K : ℕ) :=
  ∃ f : Fin K → Set Plane, (⋃ i, f i) = P ∧
    ∀ i, regularJob (f i) ∧ ∃ u, ∀ x ∈ f i, Sq d u x

def meshPlan (D : ℤ) (F : Set Plane) (K : ℕ) :=
  ∃ f : Fin K → Set Rect, (⋃ i, material (f i)) = F ∧
    ∀ i, (f i).Finite ∧ ordered (f i) ∧ IsConnected (material (f i)) ∧
      ∃ u, ∀ x ∈ material (f i), Sq D u x

theorem jobs_boxes {D : ℝ} (c : jobs D F K) : HasBoxes D F K := by
  obtain ⟨f,rfl,h⟩ := c
  choose u hu using fun i => (h i).2
  refine ⟨u,?_⟩
  intro p hp
  obtain ⟨i,hp⟩ := mem_iUnion.mp hp
  exact ⟨i,hu i p hp⟩

theorem scaled_fit (hk : 0 < K) {u : Plane} (h : ∀ x ∈ F, Sq D u x) :
    ∃ v, ∀ x ∈ scaled K F, Sq (side D K) v x := by
  refine ⟨(8*(K:ℝ)*u.1-1,8*(K:ℝ)*u.2-1),?_⟩
  intro p hp
  obtain ⟨x,hx,a,b⟩ := (scaled_iff hk p).mp hp
  obtain ⟨l,r,t,s⟩ := h x hx
  have w : 0 ≤ 8*(K:ℝ) := by positivity
  rw [abs_le] at a b
  simp only [Sq,side]
  push_cast
  exact ⟨by linarith [mul_le_mul_of_nonneg_left l w],by linarith [mul_le_mul_of_nonneg_left r w],
    by linarith [mul_le_mul_of_nonneg_left t w],by linarith [mul_le_mul_of_nonneg_left s w]⟩

theorem expand_plan (hk : 0 < K) (h : meshPlan D F K) :
    jobs (side D K) (scaled K F) K := by
  obtain ⟨f,rfl,hf⟩ := h
  refine ⟨fun i => scaled K (material (f i)), (scaled_union hk _).symm,?_⟩
  intro i
  obtain ⟨fin,ord,conn,u,fit⟩ := hf i
  exact ⟨⟨connected_interior hk conn,(thick_properties hk fin ord).1⟩,scaled_fit hk fit⟩

theorem connected_transfer (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (inc : tiles (points G m k) ⊆ F)
    (plan : Clique G m k → meshPlan (len m) F (blocks k).card) :
    jobs (side (len m) (blocks k).card) (scaled (blocks k).card F) (blocks k).card ↔
      Clique G m k :=
  ⟨fun h => extension_sound hm hk ir inc (jobs_boxes h),
    fun c => expand_plan (budget_pos hk) (plan c)⟩

theorem polygon_transfer (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    {S : Set Rect} (fin : S.Finite) (ord : ordered S) (conn : IsConnected (material S))
    (inc : tiles (points G m k) ⊆ material S)
    (plan : Clique G m k → meshPlan (len m) (material S) (blocks k).card) :
    regularJob (scaled (blocks k).card (material S)) ∧
    (jobs (side (len m) (blocks k).card) (scaled (blocks k).card (material S)) (blocks k).card ↔
      Clique G m k) ∧
    (HasBoxes (side (len m) (blocks k).card) (scaled (blocks k).card (material S)) (blocks k).card ↔
      Clique G m k) := by
  have bp := budget_pos hk
  have hj := connected_transfer hm hk ir inc plan
  exact ⟨⟨connected_interior bp conn,(thick_properties bp fin ord).1⟩,hj,
    extension_sound hm hk ir inc,fun c => jobs_boxes (hj.mpr c)⟩
end SmallCover.Draft.Mesh
