import SmallCover.Draft.WidthFormula

/-! The hypergraph construction with an explicit radius and no embedding or clearance hypothesis. Each wire contributes one rational hull. The compact regular solid has connected interior and spherical boundary patches. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric Grid Node
variable {E V : Type} [Fintype E] (H : E → Class → V) {A : Finset Class} {ε : ℝ}

variable [Numbering (Node E V)]
def shellTube (A : Finset Class) (ε : ℝ) (w : Wire E A) :=
  cthickening (width H A ε:ℝ) (axis H (position H A ε) w)

omit [Fintype E] in
omit [Numbering (Node E V)] in
theorem wire_distinct (w : Wire E A) : (endpoints H w).1 ≠ (endpoints H w).2 :=
  fun e => (height_step H (wire_step H w)).ne (congrArg height e)

theorem isolated_tip (h : RangeOK A ε) (e : E) (i : Wire E A)
    (hi : position H A ε (tip e) ∈ shellTube H A ε i) : i = .inl e := by
  obtain ⟨y,hy,ey⟩ := width_foot H h i hi
  have safe := width_safe H h
  exact tip_only H _ _ ((position_margin H h).isolate safe
    (active_ends H A i).1 (active_ends H A i).2 (active_ends H A (.inl e)).1
    (wire_distinct H i) hy (fun j => (ey j).trans (le_add_of_nonneg_right safe.pos.le)))

theorem shell_contact (h : RangeOK A ε) (i j : Wire E A) (z : Space)
    (hi : z ∈ shellTube H A ε i) (hj : z ∈ shellTube H A ε j) (e : i ≠ j) :
    ∃ v, onWire H i v ∧ onWire H j v ∧ near (ε/100) z (position H A ε v) := by
  obtain ⟨x,hx,zx⟩ := width_foot H h i hi
  obtain ⟨y,hy,zy⟩ := width_foot H h j hj
  refine (position_margin H h).common (width_safe H h)
    (active_ends H A i).1 (active_ends H A i).2 (active_ends H A j).1 (active_ends H A j).2
    (wire_distinct H i) (wire_distinct H j)
    (fun eq => e (wire_names H (Prod.ext eq.1 eq.2))) ?_ hx hy zx zy
  rintro ⟨g,f⟩
  have a := height_step H (wire_step H i)
  rw [g,f] at a
  exact (not_le_of_gt (height_step H (wire_step H j))) a.le

def realizationOf (h : RangeOK A ε) : Realization H A ε := by
  have hr := (width_safe H h).pos
  have edge (w : Wire E A) (u) (e : onWire H w u) :
      position H A ε u ∈ interior (shellTube H A ε w) := by
    apply thickening_subset_interior_cthickening
    apply self_subset_thickening hr
    rcases e with rfl|rfl
    · exact left_mem_segment ℝ _ _
    exact right_mem_segment ℝ _ _
  have ne (w) : (interior (shellTube H A ε w)).Nonempty := ⟨_,edge w _ (.inl rfl)⟩
  have cv (w) : Convex ℝ (shellTube H A ε w) := (convex_segment _ _).cthickening _
  refine ⟨position H A ε,shellTube H A ε,(rational_embedding H A h.hp).perturb,
    fun w => ((cv w).closure_interior_eq_closure_of_nonempty_interior (ne w)).trans
      isClosed_cthickening.closure_eq,fun w => (cv w).interior.isConnected (ne w),
    edge,?_,shell_contact H h⟩
  intro i x hx
  obtain ⟨y,hy,m⟩ := width_foot H h i hx
  exact ⟨y,hy,fun j => (m j).trans (width_safe H h).thin.le⟩

theorem hull_vertices (h : RangeOK A ε) (w : Wire E A) :
    ∃ f : Bool × (Fin 3 → Bool) → Space, (∀ k, RatPoint (f k)) ∧
      (realizationOf H h).body w = convexHull ℝ (range f) :=
  ⟨_,extreme_rational (position_rational H A ε (endpoints H w).1)
    (position_rational H A ε (endpoints H w).2) (width H A ε),
      tube_hull _ _ (width_safe H h).pos.le⟩

theorem constructed_gap [Nonempty E] (h : RangeOK A ε) (ha : A.Nonempty) :
    let T := realizationOf H h
    IsCompact T.solid ∧ SpherePatches T.solid ∧
    IsConnected (interior T.solid) ∧ closure (interior T.solid) = T.solid ∧
    T.solid ⊆ Cube (fun _ => -5/8-2*(ε/100)) 2 ∧
    (∀ e i, T.pos (.tip e) ∈ T.body i → i = .inl e) ∧
    ∀ n, (Jobs T.solid T.localDemand 1 n ↔ budgetVC H A n) ∧
      (Jobs T.solid T.localDemand (1+ε) n ↔ budgetVC H A n) ∧
      (Jobs T.solid T.solid (1+ε) n → budgetVC H A n) ∧
      (Jobs T.solid T.solid 1 n → Jobs T.solid T.solid (1+ε) n) ∧
      (budgetVC H A n → Jobs T.solid T.solid 1 (n+3*A.card)) := by
  intro T
  have s := tube_surface T (r:=(width H A ε:ℝ)) (fun _ => rfl)
  exact ⟨s.1,s.2,tube_interior_connected T ha,solid_regular T,solid_box T h,isolated_tip H h,
    fun n => ⟨(local_optimum T h ha n).1,(local_optimum T h ha n).2,global_optimum T h ha n⟩⟩

end SmallCover.Draft.Stars
