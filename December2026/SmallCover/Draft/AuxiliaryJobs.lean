import SmallCover.Draft.WireBounds
import SmallCover.Draft.FiberJobs

/-! Complete unit jobs for a selected vertex and for one remote hub. Only the stem tubes can enter the local demand. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} {H : E → Class → V} {A : Finset Class} {ε : ℝ}
variable (R : Realization H A ε) (h : RangeOK A ε)
def Realization.vertexJob (R : Realization H A ε) (v : Vertex A V) :=
  R.job (padded ε (vertexLow ε v.1)) (hub v.1 v.2)
def Realization.extraJob (R : Realization H A ε) (p : ↥A × Fin 3) :=
  R.job (padded ε (stageLow ε p.1 p.2)) (remote p.1 p.2)

include h
theorem selected_stem (e : E) (c : ↥A) :
    Good R.solid 1 (R.vertexJob (c,H e c)) ∧ R.body (.inl e) ⊆ R.vertexJob (c,H e c) := by
  let u := hub (V:=V) (E:=E) c (H e c)
  let o := padded ε (vertexLow ε c)
  obtain ⟨stem,legs⟩ := vertex_tubes R h e c
  have endIn : R.pos u ∈ R.fiber o u := seed R o u (legs 2 2 (by decide)) (.inr rfl)
  have t₂ := take_stage R o u e c 2 (legs 2) (.inl endIn)
  have t₁ := take_stage R o u e c 1 (legs 1) (.inl t₂.1)
  have t₀ := take_stage R o u e c 0 (legs 0) (.inl t₁.1)
  exact ⟨fiber_job R o u endIn,(extend R o u stem (a:=junction e) (b:=tip e)
    (.inr rfl) (.inl rfl) t₀.1).2⟩

theorem remote_stage (e : E) (c : ↥A) (d : Fin 3) :
    Good R.solid 1 (R.extraJob (c,d)) ∧
      ∀ l : Fin 4, R.body (.inr (e,c,d,l)) ⊆ R.extraJob (c,d) := by
  let u := remote (V:=V) (E:=E) c d
  let o := padded ε (stageLow ε c d)
  have all := auxiliary_tubes R h e c d
  have start := seed R o u (all 3) (.inr rfl)
  have spoke := extend R o u (all 3) (a:=u) (b:=turn e c (3*d.val+2)) (.inr rfl) (.inl rfl) start
  have eq : milestone H e c (3*d.val+2) = turn e c (3*d.val+2) := by fin_cases d <;> rfl
  have stage := take_stage R o u e c d (fun l _ => all l) (.inr (by rw [eq]; exact spoke.1))
  refine ⟨fiber_job R o u start,?_⟩
  intro l
  by_cases t : l = 3
  · exact t.symm ▸ spoke.2
  exact stage.2 l t

def testCube := Cube (fun _ => -7/8) 1
def Realization.localDemand (R : Realization H A ε) := closure (interior R.solid ∩ interior testCube)

theorem local_tip (e : E) : R.pos (tip e) ∈ R.localDemand := by
  let U := {x : Space | ∀ j, x j ∈ Ioo (-7/8:ℝ) (1/8)}
  have op : IsOpen U := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (continuous_apply j)
  have sub : U ⊆ testCube := by
    intro x hx j
    exact ⟨(hx j).1.le,by linarith [(hx j).2]⟩
  refine subset_closure ⟨R.tip_in_solid e,interior_maximal sub op ?_⟩
  intro j
  have b := abs_le.mp (R.close (tip e) j)
  simp only [nominal] at b
  constructor <;> linarith [h.he]

theorem stem_only [Fintype E] : R.localDemand ⊆ ⋃ e, R.body (.inl e) := by
  apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => R.closed _)
  rintro x ⟨hx,hc⟩
  obtain ⟨w,hw⟩ := mem_iUnion.mp (show x ∈ R.solid from interior_subset hx)
  rcases w with e|⟨e,c,d,l⟩
  · exact mem_iUnion.mpr ⟨e,hw⟩
  let j := d+2
  have n : j ≠ d := by dsimp [j]; fin_cases d <;> decide
  have n' : j ≠ succAxis d := by dsimp [j]; fin_cases d <;> decide
  obtain ⟨a,b⟩ := stage_ends h H e c d l
  have eq : nominal ε (endpoints H (.inr (e,c,d,l) : Wire E A)).2 j = 1/4 := by
    rcases b with g|⟨_,g⟩
    · exact g.2 j n
    rw [g]; simp [nominal,n']
  have low := (tube_range R (w:=.inr (e,c,d,l)) (j:=j) (l:=1/4) (u:=1/4)
    (by rw [a.2 j n]; exact ⟨le_rfl,le_rfl⟩) (by rw [eq]; exact ⟨le_rfl,le_rfl⟩) hw).1
  have up := (show x ∈ testCube from interior_subset hc) j
  dsimp only at up
  exfalso
  linarith [h.he,up.2]

end SmallCover.Draft.Stars
