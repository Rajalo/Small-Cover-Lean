import SmallCover.Draft.TubePath

/-! The finite incidence graph and its coordinates. Each stage has three ordinary legs and a spoke. Class labels outside the finite set never stand for real vertices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node Grid Set
variable {E V : Type}
abbrev Wire (E : Type) (A : Finset Class) := E ⊕ (E × ↥A × Fin 3 × Fin 4)
def succAxis (d : Fin 3) : Fin 3 := d+1
def nominal (ε : ℝ) : Node E V → Space
  | tip _ => fun _ => 0
  | turn _ c i => fun j => if i = 3*j.val+1 then start ε (c j) else
      if i = 3*j.val+2 then start ε (c j)+1-ε else 1/4
  | remote _ d => fun j => if j = succAxis d then 9/8 else 1/4
  | _ => fun _ => 1/4
def milestone (H : E → Class → V) (e : E) (c : Class) : ℕ → Node E V
  | 0 => junction e
  | 9 => hub c (H e c)
  | j => turn e c j
def endpoints (H : E → Class → V) {A : Finset Class} :
    Wire E A → Node E V × Node E V
  | .inl e => (tip e,junction e)
  | .inr (e,c,d,l) =>
    if l = 3 then (turn e c (3*d.val+2),remote c d)
    else (milestone H e c (3*d.val+l.val),milestone H e c (3*d.val+l.val+1))

theorem wire_step (H : E → Class → V) {A : Finset Class} (w : Wire E A) :
    Step H (endpoints H w).1 (endpoints H w).2 := by
  rcases w with e|⟨e,c,d,l⟩
  · exact .stem _
  fin_cases d <;> fin_cases l <;>
    first | exact .first _ _ | exact .last _ _ | exact .spoke _ _ _ | exact .next _ _ _

structure Realization (H : E → Class → V) (A : Finset Class) (ε : ℝ) where
  pos : Node E V → Space
  body : Wire E A → Set Space
  close : ∀ u, near (ε/100) (pos u) (nominal ε u)
  regular : ∀ i, closure (interior (body i)) = body i
  connected : ∀ i, IsConnected (interior (body i))
  attach : ∀ i u, u = (endpoints H i).1 ∨ u = (endpoints H i).2 → pos u ∈ interior (body i)
  thin : ∀ i x, x ∈ body i → ∃ y ∈ segment ℝ (pos (endpoints H i).1) (pos (endpoints H i).2),
    near (ε/100) x y
  joint : ∀ i j x, x ∈ body i → x ∈ body j → i ≠ j →
    ∃ w, (w = (endpoints H i).1 ∨ w = (endpoints H i).2) ∧
      (w = (endpoints H j).1 ∨ w = (endpoints H j).2) ∧ near (ε/100) x (pos w)

variable {H : E → Class → V} {A : Finset Class} {ε : ℝ}
def Realization.solid (R : Realization H A ε) := ⋃ i, R.body i
theorem Realization.closed (R : Realization H A ε) (i) : IsClosed (R.body i) :=
  (R.regular i) ▸ isClosed_closure
def Realization.tubes (R : Realization H A ε) : Tubes (Wire E A) (Node E V) (ε/100) :=
  ⟨R.pos,R.body,fun i u => u = (endpoints H i).1 ∨ u = (endpoints H i).2,R.closed,R.joint⟩

theorem turn_class {e : E} {c : Class} {j : ℕ} {w : Wire E A}
    (h : turn e c j = (endpoints H w).1 ∨ turn e c j = (endpoints H w).2) : c ∈ A := by
  have aux (a : ↥A) (f : E) (n : ℕ) (g : turn e c j = milestone H f a n) : c ∈ A := by
    unfold milestone at g
    split at g <;> cases g
    exact a.property
  rcases w with f|⟨f,a,d,l⟩
  · simp [endpoints] at h
  simp only [endpoints] at h
  split at h
  · rcases h with h|h <;> cases h
    exact a.property
  · exact h.elim (aux a f _) (aux a f _)

theorem Realization.tip_in (R : Realization H A ε) (e : E) :
    R.pos (tip e) ∈ interior (R.body (.inl e)) := R.attach _ _ (.inl rfl)
theorem Realization.tip_in_solid (R : Realization H A ε) (e : E) :
    R.pos (tip e) ∈ interior R.solid :=
  interior_mono (subset_iUnion R.body (.inl e)) (R.tip_in e)

theorem Realization.tip_path [Fintype E] (R : Realization H A ε) (hp : 0 < ε)
    {K : Set Space} (hc : IsPreconnected K) (sub : K ⊆ R.solid)
    {o : Space} {s : ℝ} (fit : K ⊆ Cube o s) {a b : E}
    (ha : R.pos (tip a) ∈ K) (hb : R.pos (tip b) ∈ K) :
    JoinedIn (R.tubes.graph ∩ enlarge o s (ε/100)) (R.pos (tip a)) (R.pos (tip b)) :=
  geometric_trace R.tubes (by positivity) hc fit sub (i:=.inl a) (j:=.inl b)
    (u:=tip a) (v:=tip b) (.inl rfl) (.inl rfl) ⟨ha,interior_subset (R.tip_in a)⟩
    ⟨hb,interior_subset (R.tip_in b)⟩

end SmallCover.Draft.Stars
