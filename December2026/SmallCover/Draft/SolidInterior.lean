import SmallCover.Draft.RationalTubes

/-! The interior is connected. A shared remote hub first connects all junctions. Every stage, spoke and stem is then reached by open tube interiors. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} {H : E → Class → V} {A : Finset Class}
  {ε : ℝ} (R : Realization H A ε)
theorem tube_interior_connected [Nonempty E] (ha : A.Nonempty) :
    IsConnected (interior R.solid) := by
  obtain ⟨k,hk⟩ := ha
  let a : ↥A := ⟨k,hk⟩
  let z := R.pos (remote a 0)
  let C := connectedComponentIn (interior R.solid) z
  have start : z ∈ interior R.solid := by
    let w : Wire E A := .inr (Classical.choice (inferInstance : Nonempty E),a,0,3)
    exact interior_mono (subset_iUnion R.body w) (R.attach w (remote a 0) (.inr rfl))
  have grow (w : Wire E A) {u v} (hu : onWire H w u) (hv : onWire H w v) (p : R.pos u ∈ C) :
      R.pos v ∈ C ∧ R.body w ⊆ closure C := by
    have g : interior (R.body w) ⊆ C := by
      unfold C
      rw [connectedComponentIn_eq p]
      exact (R.connected w).isPreconnected.subset_connectedComponentIn (R.attach w _ hu)
        (interior_mono (subset_iUnion R.body w))
    exact ⟨g (R.attach w _ hv),(R.regular w).symm.subset.trans (closure_mono g)⟩
  have junctions (e : E) : R.pos (junction e) ∈ C := by
    have mid := (grow (.inr (e,a,0,3)) (u:=remote a 0) (v:=turn e a 2) (.inr rfl)
      (.inl rfl) (mem_connectedComponentIn start)).1
    have low := (grow (.inr (e,a,0,1)) (u:=turn e a 2) (v:=turn e a 1)
      (.inr rfl) (.inl rfl) mid).1
    exact (grow (.inr (e,a,0,0)) (u:=turn e a 1) (v:=junction e)
      (.inr rfl) (.inl rfl) low).1
  have stage (e : E) (c : ↥A) (d : Fin 3)
      (inC : R.pos (milestone H e c (3*d.val)) ∈ C) :
      R.pos (milestone H e c (3*d.val+3)) ∈ C ∧
        ∀ l, R.body (.inr (e,c,d,l)) ⊆ closure C := by
    let f (t : ℕ) := milestone H e c (3*d.val+t)
    have l := grow (.inr (e,c,d,0)) (u:=f 0) (v:=f 1) (.inl rfl) (.inr rfl) inC
    have m := grow (.inr (e,c,d,1)) (u:=f 1) (v:=f 2) (.inl rfl) (.inr rfl) l.1
    have r := grow (.inr (e,c,d,2)) (u:=f 2) (v:=f 3) (.inl rfl) (.inr rfl) m.1
    have s := grow (.inr (e,c,d,3)) (u:=turn e c (3*d.val+2)) (v:=remote c d)
      (.inl rfl) (.inr rfl) (by
        have eq : turn e c (3*d.val+2) = f 2 := by fin_cases d <;> rfl
        exact eq.symm ▸ m.1)
    refine ⟨r.1,?_⟩
    intro j
    fin_cases j
    · exact l.2
    · exact m.2
    · exact r.2
    · exact s.2
  have all : R.solid ⊆ closure C := by
    apply iUnion_subset
    rintro (e|⟨e,c,d,l⟩)
    · exact (grow (.inl e) (u:=junction e) (v:=tip e) (.inr rfl) (.inl rfl) (junctions e)).2
    have g := stage e c 0 (junctions e)
    have b := stage e c 1 g.1
    have t := stage e c 2 b.1
    fin_cases d
    · exact g.2 l
    · exact b.2 l
    · exact t.2 l
  have con : IsConnected C := isConnected_connectedComponentIn_iff.mpr start
  exact ⟨⟨z,start⟩,con.isPreconnected.subset_closure (connectedComponentIn_subset _ _)
    (interior_subset.trans all)⟩

theorem thickened_gap [Fintype E] [Nonempty E] {p : Node E V → Space}
    (h : RangeOK A ε) (ha : A.Nonempty) (em : Embedded H A ε p) :
    ∃ (r : ℚ) (T : Realization H A ε), 0 < r ∧ (r:ℝ) < ε/100 ∧
      T.pos = p ∧ (∀ i, T.body i = Metric.cthickening (r:ℝ) (axis H p i)) ∧
      (∀ e i, T.pos (.tip e) ∈ T.body i → i = .inl e) ∧
      IsConnected (interior T.solid) ∧ closure (interior T.solid) = T.solid ∧
      T.solid ⊆ Cube (fun _ => -5/8-2*(ε/100)) 2 ∧
      ∀ n, (Jobs T.solid T.localDemand 1 n ↔ budgetVC H A n) ∧
        (Jobs T.solid T.localDemand (1+ε) n ↔ budgetVC H A n) ∧
        (Jobs T.solid T.solid (1+ε) n → budgetVC H A n) ∧
        (Jobs T.solid T.solid 1 n → Jobs T.solid T.solid (1+ε) n) ∧
        (budgetVC H A n → Jobs T.solid T.solid 1 (n+3*A.card)) := by
  obtain ⟨r,hr,hr',T,g,b,c⟩ := rational_tubes em h.hp
  exact ⟨r,T,hr,hr',g,b,c,tube_interior_connected T ha,solid_regular T,solid_box T h,
    fun n => ⟨(local_optimum T h ha n).1,(local_optimum T h ha n).2,global_optimum T h ha n⟩⟩

end SmallCover.Draft.Stars
