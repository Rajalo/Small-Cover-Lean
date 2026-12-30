import SmallCover.Draft.CrossingRule
import SmallCover.Draft.PlanarMarks

/-! Adjacent polygon edges may share endpoints. Multiple boundary cycles and holes require no change to parity. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set Grid Events
variable {n : ℕ} {E : Fin n → Edge} {P : Set Plane}

def EdgeIncidence (E : Fin n → Edge) :=
  ∀ i j, i ≠ j → ∀ z ∈ segment (E i), z ∈ segment (E j) →
    ∃ v, z = ((E i v 0:ℝ),(E i v 1:ℝ))

def slopeLine (e : Edge) : Plane →L[ℝ] ℝ :=
  ((e 1 0:ℝ)-e 0 0) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    ((e 1 1:ℝ)-e 0 1) • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem edge_flat (e : Edge) {w : Plane} (h : w ∈ segment e) :
    slopeLine e w = slopeLine e (pt e 0) := by
  obtain ⟨u,_,rfl⟩ := h
  simp [slopeLine,pt]; ring

theorem polygon_parity (h : Boundary E P) (co : IsCompact P) (inc : EdgeIncidence E) :
    PolygonParity E P := by
  intro x a g
  let L (z : ℝ) : Plane := (x.1,z)
  let A (i) := segment (E i)
  have eq : Finset.univ.filter (fun k => up (E k) x) = ahead L A x.2 := by
    ext i
    simp only [Finset.mem_filter,ahead,Finset.mem_univ,true_and,up]
    constructor
    · rintro ⟨w,m,e,t⟩
      exact ⟨w.2,t,by change (x.1,w.2) ∈ segment _; rw [← e]; exact m⟩
    rintro ⟨b,t,m⟩
    exact ⟨_,m,rfl,t⟩
  rw [eq]
  refine parity_rule h.regular co h.edges ?_ (L:=L) (by unfold L; fun_prop)
    Prod.snd continuous_snd (fun _ => rfl) ?_ ?_ x.2 a
  · intro i
    exact (isCompact_Icc.image (show Continuous (pt (E i)) by unfold pt; fun_prop)).isClosed
  · intro i j v m k
    by_contra e
    obtain ⟨u,b⟩ := inc i j (Ne.symm e) (L v) m k
    exact g _ _ (congrArg Prod.fst b)
  intro i v hit
  refine ⟨slopeLine (E i),(E i 1 0:ℝ)-E i 0 0,?_,
    fun z hz => (edge_flat _ hz).trans (edge_flat _ hit).symm,?_⟩
  · rintro e
    obtain ⟨u,_,b⟩ := hit
    have t := congrArg Prod.fst b
    change (E i 0 0:ℝ)+u*((E i 1 0:ℝ)-E i 0 0) = x.1 at t
    rw [e,mul_zero,add_zero] at t
    exact g i 0 t.symm
  intro y
  simp [slopeLine,L]; ring

end SmallCover.Draft.Ray
