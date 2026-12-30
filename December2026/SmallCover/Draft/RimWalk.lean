import SmallCover.Draft.RimGrid

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Rim
set_option maxHeartbeats 2200000

open Set Bars Filter Topology
variable {F : List Rect} {i j : ℤ} {p : Plane}

open Function
variable {C : ℤ} (A : Grid F C) (x : Point F C)

/-- All positive return times up to the vertex bound. -/
def returns : Finset ℕ :=
  (Finset.range ((nodes F C).card + 1)).filter
    (fun n => 0 < n ∧ (cycles A)^[n] x = x)

theorem found : minimalPeriod (cycles A) x ∈ returns A x := by
  have h : minimalPeriod (cycles A) x ≤ Fintype.card (Point F C) := minimalPeriod_le_card
  rw [Fintype.card_coe] at h
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
    minimalPeriod_pos_of_mem_periodicPts ((cycles A).injective.mem_periodicPts x),
    iterate_minimalPeriod⟩

def lap := (returns A x).min' ⟨_,found A x⟩

theorem lap_eq : lap A x = minimalPeriod (cycles A) x := by
  refine le_antisymm (Finset.min'_le _ _ (found A x)) ?_
  apply Finset.le_min'
  intro n hn
  obtain ⟨_,h,g⟩ := Finset.mem_filter.mp hn
  exact IsPeriodicPt.minimalPeriod_le h g

def walk : List (Point F C) := List.iterate (cycles A) x (lap A x)

theorem length_walk : (walk A x).length = minimalPeriod (cycles A) x := by
  rw [walk,List.length_iterate,lap_eq]

theorem closed_walk :
    0 < (walk A x).length ∧ (walk A x).length ≤ (nodes F C).card ∧
    (cycles A)^[(walk A x).length] x = x := by
  rw [length_walk]
  obtain ⟨w,h,e⟩ := Finset.mem_filter.mp (found A x)
  exact ⟨h,Nat.le_of_lt_succ (Finset.mem_range.mp w),e⟩

theorem no_repeat : (walk A x).Nodup := by
  apply List.nodup_iff_injective_get.mpr
  intro a b h
  apply Fin.ext
  have d := a.isLt.trans_eq (length_walk A x)
  have e := b.isLt.trans_eq (length_walk A x)
  simp only [List.get_eq_getElem,walk,List.getElem_iterate] at h
  exact iterate_injOn_Iio_minimalPeriod d e h

theorem in_walk (y : Point F C) : y ∈ walk A x ↔ (cycles A).SameCycle x y := by
  rw [walk,List.mem_iterate,lap_eq]
  constructor
  · rintro ⟨n,_,rfl⟩
    rw [Equiv.Perm.iterate_eq_pow,Equiv.Perm.sameCycle_pow_right]
  intro h
  obtain ⟨n,hn⟩ := h.exists_nat_pow_eq
  refine ⟨n % minimalPeriod (cycles A) x,
    Nat.mod_lt _ (minimalPeriod_pos_of_mem_periodicPts ((cycles A).injective.mem_periodicPts x)),?_⟩
  rw [iterate_mod_minimalPeriod_eq,Equiv.Perm.iterate_eq_pow,hn]

def first : Prop := ∀ y ∈ walk A x, toLex x.val ≤ toLex y.val

instance : Decidable (first A x) := by unfold first; infer_instance

def leaders : Finset (Point F C) := (nodes F C).attach.filter (fun t => first A t)

theorem leader : ∃! y, y ∈ leaders A ∧ x ∈ walk A y := by
  classical
  have h : (walk A x).toFinset.Nonempty :=
    ⟨x,List.mem_toFinset.mpr ((in_walk A x x).mpr .rfl)⟩
  obtain ⟨y,m,p⟩ := Finset.exists_min_image (walk A x).toFinset (fun v => toLex v.val) h
  have xy := (in_walk A x y).mp (List.mem_toFinset.mp m)
  have a : first A y := by
    intro z hz
    exact p z (List.mem_toFinset.mpr ((in_walk A x z).mpr (xy.trans ((in_walk A y z).mp hz))))
  refine ⟨y,⟨Finset.mem_filter.mpr ⟨Finset.mem_attach ..,a⟩,(in_walk A y x).mpr xy.symm⟩,?_⟩
  rintro z ⟨hz,wx⟩
  have zy := ((in_walk A z x).mp wx).trans xy
  have le := (Finset.mem_filter.mp hz).2 y ((in_walk A z y).mpr zy)
  exact Subtype.ext (toLex.injective (le_antisymm le (a z ((in_walk A y z).mpr zy.symm))))

end SmallCover.Draft.Mesh.Rim

