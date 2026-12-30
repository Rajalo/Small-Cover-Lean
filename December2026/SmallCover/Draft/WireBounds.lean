import SmallCover.Draft.GeometricStar

/-! Margins for the vertex, auxiliary and local boxes. These estimates include both perturbation of the endpoints and the tube width. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type} {H : E → Class → V} {A : Finset Class} {ε : ℝ}
structure RangeOK (A : Finset Class) (ε : ℝ) : Prop where
  hp : 0 < ε
  he : ε ≤ 1/16
  bound : ∀ c ∈ A, ∀ i, (c i:ℝ) ≤ 1/(8*ε)

def inStage (ε : ℝ) (c : Class) (d : Fin 3) (p : Space) :=
  (start ε (c d) ≤ p d ∧ p d ≤ start ε (c d)+1-ε) ∧
  (∀ j, j ≠ d → p j = 1/4)

theorem milestone_stage (h : RangeOK A ε) (H : E → Class → V)
    (e : E) (c : ↥A) (d : Fin 3) (k : ℕ) (hk : k ≤ 3) :
    inStage ε c d (nominal ε (milestone H e c (3*d.val+k))) := by
  obtain ⟨l,u,_⟩ := margins h.hp h.he _ (h.bound _ c.property d)
  have aux : inStage ε c d (fun _ => 1/4) := ⟨⟨by linarith,u.le⟩,fun _ _ => rfl⟩
  unfold milestone
  split
  · exact aux
  · exact aux
  · constructor
    · simp only [nominal]
      split_ifs <;> constructor <;> linarith [h.he]
    · intro j hj
      have a : 3*d.val+k ≠ 3*j.val+1 := by omega
      have b : 3*d.val+k ≠ 3*j.val+2 := by omega
      simp only [nominal,if_neg a,if_neg b]

theorem stage_ends (h : RangeOK A ε) (H : E → Class → V)
    (e : E) (c : ↥A) (d : Fin 3) (l : Fin 4) :
    let w : Wire E A := .inr (e,c,d,l)
    inStage ε c d (nominal ε (endpoints H w).1) ∧
      ((inStage ε c d (nominal ε (endpoints H w).2)) ∨
        (l = 3 ∧ (endpoints H w).2 = remote c d)) := by
  dsimp only [endpoints]
  split
  · rename_i eq
    refine ⟨?_,Or.inr ⟨eq,rfl⟩⟩
    have g := milestone_stage h H e c d 2 (by decide)
    have a : 3*d.val+2 ≠ 9 := by omega
    unfold milestone at g
    split at g <;> first | omega | exact g
  · rename_i ne
    exact ⟨milestone_stage h H e c d l.val (by omega),
      .inl (by rw [Nat.add_assoc]; exact milestone_stage h H e c d (l.val+1) (by omega))⟩

def core (ε : ℝ) (o : Space) (x : Space) :=
  ∀ j, o j ≤ x j ∧ x j ≤ o j + 1 - 4*(ε/100)
def padded (ε : ℝ) (o : Space) : Space := fun i => o i-2*(ε/100)
def vertexLow (ε : ℝ) (c : Class) : Space := fun j => start ε (c j)
def stageLow (ε : ℝ) (c : Class) (d : Fin 3) : Space :=
  fun j => if j = d then start ε (c j) else 1/4

theorem tube_range (R : Realization H A ε) {w : Wire E A} {j : Fin 3} {l u : ℝ}
    (a : nominal ε (endpoints H w).1 j ∈ Icc l u)
    (b : nominal ε (endpoints H w).2 j ∈ Icc l u)
    {x} (hx : x ∈ R.body w) : l-2*(ε/100) ≤ x j ∧ x j ≤ u+2*(ε/100) := by
  obtain ⟨y,hy,ey⟩ := R.thin w x hx
  have cv : Convex ℝ {p : Space | p j ∈ Icc (l-ε/100) (u+ε/100)} := by
    intro x h₁ z h₂ s t hs ht he
    exact (convex_Icc (l-ε/100) (u+ε/100) (𝕜:=ℝ)) h₁ h₂ hs ht he
  have g (n) (hn : nominal ε n j ∈ Icc l u) : R.pos n j ∈ Icc (l-ε/100) (u+ε/100) := by
    constructor <;> linarith [hn.1,hn.2,abs_le.mp (R.close n j)]
  have yg : y j ∈ Icc (l-ε/100) (u+ε/100) := cv.segment_subset (g _ a) (g _ b) hy
  constructor <;> linarith [yg.1,yg.2,abs_le.mp (ey j)]

theorem tube_box (R : Realization H A ε) {w : Wire E A} {o : Space}
    (a : core ε o (nominal ε (endpoints H w).1))
    (b : core ε o (nominal ε (endpoints H w).2)) :
    R.body w ⊆ Cube (padded ε o) 1 := by
  intro x hx j
  obtain ⟨l,u⟩ := tube_range R (w:=w) (j:=j) (l:=o j) (u:=o j+1-4*(ε/100)) (a j) (b j) hx
  exact ⟨l,by unfold padded; linarith⟩

theorem stage_core (h : RangeOK A ε) (c : ↥A) {d : Fin 3} {x : Space}
    (g : inStage ε c d x) :
    core ε (vertexLow ε c) x ∧ core ε (stageLow ε c d) x := by
  have h₁ (j : Fin 3) := margins h.hp h.he _ (h.bound _ c.property j)
  constructor <;> intro j <;> obtain ⟨l,u,v,_,_⟩ := h₁ j
  · unfold vertexLow
    by_cases e : j = d
    · subst j; exact ⟨g.1.1,by linarith [g.1.2]⟩
    rw [g.2 _ e]
    constructor <;> linarith
  · unfold stageLow
    split
    · subst j; exact ⟨g.1.1,by linarith [g.1.2]⟩
    · rename_i ne
      rw [g.2 _ ne]
      constructor <;> linarith [h.he]

theorem vertex_tubes (R : Realization H A ε) (h : RangeOK A ε) (e : E) (c : ↥A) :
    R.body (.inl e) ⊆ Cube (padded ε (vertexLow ε c)) 1 ∧
    ∀ d (l : Fin 4), l ≠ 3 → R.body (.inr (e,c,d,l)) ⊆ Cube (padded ε (vertexLow ε c)) 1 := by
  constructor
  · apply tube_box R <;> intro j <;> obtain ⟨a,b,g,_⟩ := margins h.hp h.he _ (h.bound _ c.property j)
    all_goals simp only [endpoints,vertexLow,nominal]; constructor <;> linarith [h.hp]
  · intro d l ne
    obtain ⟨a,b⟩ := stage_ends h H e c d l
    exact tube_box R (stage_core h c a).1 (stage_core h c (b.resolve_right (fun t => ne t.1))).1

theorem auxiliary_tubes (R : Realization H A ε) (h : RangeOK A ε)
    (e : E) (c : ↥A) (d : Fin 3) (l : Fin 4) :
    R.body (.inr (e,c,d,l)) ⊆ Cube (padded ε (stageLow ε c d)) 1 := by
  obtain ⟨a,b⟩ := stage_ends h H e c d l
  apply tube_box R (stage_core h c a).2
  rcases b with g|⟨_,g⟩
  · exact (stage_core h c g).2
  rw [g]
  intro j
  obtain ⟨l,u,v,w,_⟩ := margins h.hp h.he _ (h.bound _ c.property j)
  have ne : d ≠ succAxis d := by fin_cases d <;> decide
  simp only [stageLow,nominal]
  split_ifs <;> first | exact (ne (by subst j; assumption)).elim | constructor <;> linarith [h.hp,h.he]

end SmallCover.Draft.Stars
