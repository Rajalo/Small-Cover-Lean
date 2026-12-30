import SmallCover.Draft.RationalWires

/-! There can be no triangle among the wire edges. Any concurrent subfamily therefore has a common vertex, even after the tubes have been thickened. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Set
variable {E V : Type} {A : Finset Class} {H : E → Class → V} {ε : ℝ}
def grade : Node E V → ℕ
  | remote .. => 13
  | tip _ => 0
  | junction _ => 1
  | turn _ _ i => i+1
  | hub .. => 10

def jumps (i j : ℕ) := i < j ∧ (i+1)%3 = j%3
def linked (i j : ℕ) := jumps i j ∨ jumps j i
theorem step_grade {a b : Node E V} (h : Step H a b) : jumps (grade a) (grade b) := by
  cases h with
  | stem | first | last => simp [grade,jumps]
  | next e c i => exact ⟨Nat.lt_succ_self _,rfl⟩
  | spoke e c d => fin_cases d <;> simp [grade,jumps]

theorem linked_grade (w : Wire E A) {a b : Node E V} (ha : onWire H w a)
    (hb : onWire H w b) (ne : a ≠ b) : linked (grade a) (grade b) := by
  have h := step_grade (wire_step H w)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (ne rfl).elim
  · exact .inl h
  · exact .inr h
  exact (ne rfl).elim

theorem no_triangle {i j k : ℕ} (h : jumps i j) (g : linked i k) (f : linked j k) :
    False := by
  unfold linked jumps at *
  omega

theorem Realization.through_one (R : Realization H A ε) {x : Space} (hx : x ∈ R.solid) :
    ∃ v, ∀ i, x ∈ R.body i → onWire H i v := by
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  have share (i j) (hi : x ∈ R.body i) (hj : x ∈ R.body j) :
      ∃ v, onWire H i v ∧ onWire H j v := by
    by_cases e : i = j
    · subst j
      exact ⟨_,Or.inl rfl,Or.inl rfl⟩
    obtain ⟨v,a,b,_⟩ := R.joint i j x hi hj e
    exact ⟨v,a,b⟩
  by_contra! no
  obtain ⟨i,hi,ni⟩ := no (endpoints H w).1
  obtain ⟨j,hj,nj⟩ := no (endpoints H w).2
  obtain ⟨u,hu,iu⟩ := share w i hw hi
  obtain ⟨v,hv,jv⟩ := share w j hw hj
  obtain ⟨z,iz,jz⟩ := share i j hi hj
  have eq₁ := hu.resolve_left (fun e => ni (e ▸ iu))
  have eq₂ := hv.resolve_right (fun e => nj (e ▸ jv))
  subst u v
  exact no_triangle (step_grade (wire_step H w))
    (linked_grade j jv jz (fun e => ni (e.symm ▸ iz)))
    (linked_grade i iu iz (fun e => nj (e.symm ▸ jz)))

end SmallCover.Draft.Stars
