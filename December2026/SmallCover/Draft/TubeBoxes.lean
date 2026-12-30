import SmallCover.Draft.TubeElimination

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events

/-! The two extreme corners of each endpoint box suffice. -/
abbrev BoxEnds := Bool → Bool → Fin 3 → ℚ
abbrev Bound := Bool ⊕ (Fin 3 × Bool)

def constraints (r : BoxEnds) : Bound → Test
  | .inl false => ⟨-1,blank⟩
  | .inl true => ⟨1,⟨fun _ => 0,1⟩⟩
  | .inr (j,false) =>
    ⟨r false false j-r true false j, ⟨fun k => if k = j then 1 else 0,-r true false j⟩⟩
  | .inr (j,true) =>
    ⟨r true true j-r false true j, ⟨fun k => if k = j then -1 else 0,r true true j⟩⟩

def spans (r : BoxEnds) (x : Space) (t : ℝ) :=
  ∀ i, (constraints r i).slope*t ≤ (constraints r i).rhs.atX x

def describes (r : BoxEnds) (a b : Space) (w : ℝ) :=
  ∀ u v i, (r u v i:ℝ) = (if u then a else b) i + if v then w else -w

variable {r : BoxEnds} {a b x : Space} {w t : ℝ}

theorem spans_iff (g : describes r a b w) :
    spans r x t ↔ t ∈ Icc (0:ℝ) 1 ∧ ∀ i,
      |x i - ((1-t)*a i+t*b i)| ≤ w := by
  unfold describes at g
  have left (i) : (constraints r (.inr (i,false))).slope*t ≤
      (constraints r (.inr (i,false))).rhs.atX x ↔ -w ≤ x i - ((1-t)*a i+t*b i) := by
    simp [constraints,Row.atX,g,apply_ite (Rat.cast (K:=ℝ)),ite_mul]
    constructor <;> intro h <;> linarith
  have right (i) : (constraints r (.inr (i,true))).slope*t ≤
      (constraints r (.inr (i,true))).rhs.atX x ↔ x i - ((1-t)*a i+t*b i) ≤ w := by
    simp [constraints,Row.atX,g,apply_ite (Rat.cast (K:=ℝ)),ite_mul]
    constructor <;> intro h <;> linarith
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,fun i => abs_le.mpr ⟨(left i).mp (h _),(right i).mp (h _)⟩⟩
    · simpa [constraints,blank_val] using h (.inl false)
    simpa [constraints,Row.atX] using h (.inl true)
  rintro ⟨⟨u,v⟩,h⟩ (s|⟨i,z⟩)
  · cases s
    · simpa [constraints,blank_val] using u
    simpa [constraints,Row.atX] using v
  cases z
  · exact (left i).mpr (abs_le.mp (h i)).1
  exact (right i).mpr (abs_le.mp (h i)).2

open Metric
open scoped Pointwise in
theorem box_iff (g : describes r a b w) (hw : 0 ≤ w) :
    (∀ i, 0 ≤ (projected (constraints r) i).atX x) ↔
      x ∈ cthickening w (segment ℝ a b) := by
  rw [project_iff,← (isCompact_segment a b).add_closedBall_zero hw,
    segment_eq_image,closedBall_pi _ hw]
  constructor
  · rintro ⟨t,e⟩
    obtain ⟨u,h⟩ := (spans_iff g).mp e
    let y := (1-t) • a + t • b
    refine mem_add.mpr ⟨y,⟨t,u,rfl⟩,x-y,?_,by abel⟩
    intro i _
    rw [mem_closedBall,Real.dist_eq]
    simpa [y] using h i
  intro e
  obtain ⟨_,⟨t,u,rfl⟩,z,v,rfl⟩ := mem_add.mp e
  refine ⟨t,(spans_iff g).mpr ⟨u,fun i => ?_⟩⟩
  have l := v i (mem_univ i)
  rw [mem_closedBall,Real.dist_eq] at l
  simpa using l

theorem constraint_size {n : ℕ} (h : ∀ i j k, RatBits (r i j k) n) (u) :
    (constraints r u).sized (n+n+1) := by
  have z := ratBits_one.mono (Nat.zero_le (n+n+1))
  rcases u with (p|⟨i,q⟩)
  · cases p
    · exact ⟨z.neg,blank_size _⟩
    exact ⟨z,fun _ => ratBits_zero _,z⟩
  cases q
  · exact ⟨(h _ _ _).sub (h _ _ _),fun k => by
      simp only [constraints]; split
      · exact z
      exact ratBits_zero _,((h _ _ _).neg.mono (by omega))⟩
  exact ⟨(h _ _ _).sub (h _ _ _),fun k => by
    simp only [constraints];split
    · exact z.neg
    exact ratBits_zero _,(h _ _ _).mono (by omega)⟩

end SmallCover.Draft.Stars.Fans

