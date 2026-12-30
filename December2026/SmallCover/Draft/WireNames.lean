import SmallCover.Draft.SolidInterior

/-! Injectivity and acyclicity of the directed wire list. Every ordinary leg carries its index at the source and its incidence at a private turn. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Node
variable {E V : Type} {A : Finset Class} (H : E → Class → V)

def height : Node E V → ℕ
  | tip _ => 0
  | junction _ => 1
  | turn _ _ i => i+1
  | hub .. => 10
  | remote .. => 11
theorem height_step {u v : Node E V} (h : Step H u v) : height u < height v := by
  cases h <;> simp only [height] <;> omega

theorem height_mark (e c) {i : ℕ} (hi : i ≤ 9) :
    height (milestone H e c i) = i+1 := by
  interval_cases i <;> rfl

theorem private_mark {e e' : E} {c c' : Class} {i : ℕ} (hi : i ≤ 8)
    (h : (milestone H e c i, milestone H e c (i+1)) =
         (milestone H e' c' i, milestone H e' c' (i+1))) :
    e = e' ∧ c = c' := by
  interval_cases i <;> simp [milestone] at h <;> tauto

theorem segment_names {e e' : E} {c c' : Class} {i j : ℕ} (hi : i ≤ 8) (hj : j ≤ 8)
    (h : (milestone H e c i, milestone H e c (i+1)) =
         (milestone H e' c' j, milestone H e' c' (j+1))) :
    e = e' ∧ c = c' ∧ i = j := by
  have k := congrArg (fun u : Node E V × Node E V => height u.1) h
  simp only [height_mark H e c (show i ≤ 9 by omega),
    height_mark H e' c' (show j ≤ 9 by omega)] at k
  have : j = i := by omega
  subst j
  exact ⟨(private_mark H hi h).1, (private_mark H hi h).2,rfl⟩

theorem wire_names : Function.Injective (endpoints H (A:=A)) := by
  rintro (e|⟨e,c,d,l⟩) (f|⟨f,b,i,j⟩) h
  · simpa [endpoints] using h
  · have a := congrArg (fun u : Node E V × Node E V => height u.1) h
    by_cases hj : j = 3
    · simp [endpoints,hj,height] at a
    simp only [endpoints, if_neg hj, height_mark H f b (show 3*i.val+j.val ≤ 9 by omega)] at a
    simp [height] at a
  · have a := congrArg (fun u : Node E V × Node E V => height u.1) h
    by_cases hl : l = 3
    · simp [endpoints,hl,height] at a
    simp only [endpoints, if_neg hl, height_mark H e c (show 3*d.val+l.val ≤ 9 by omega)] at a
    simp [height] at a
  simp only [endpoints] at h
  split_ifs at h with hl hj hj
  · simp at h
    obtain ⟨⟨rfl,hc,_⟩,_,rfl⟩ := h
    cases Subtype.ext hc
    subst l j
    rfl
  · have g := congrArg (fun u : Node E V × Node E V => height u.2) h
    simp only [height_mark H f b (show 3*i.val+j.val+1 ≤ 9 by omega)] at g
    change 11 = _ at g
    omega
  · have g := congrArg (fun u : Node E V × Node E V => height u.2) h
    simp only [height_mark H e c (show 3*d.val+l.val+1 ≤ 9 by omega)] at g
    change _ = 11 at g
    omega
  obtain ⟨rfl,hc,g⟩ := segment_names H (by omega) (by omega) h
  cases Subtype.ext hc
  obtain rfl : d = i := by omega
  obtain rfl : l = j := by omega
  rfl

theorem tip_only (e : E) (w : Wire E A) (h : onWire H w (.tip e)) : w = .inl e := by
  rcases w with f|⟨f,c,d,l⟩
  · simpa [onWire,endpoints,eq_comm] using h
  have a := height_step H (wire_step H (.inr (f,c,d,l) : Wire E A))
  rcases h with h|h
  · have g := congrArg height h
    by_cases hl : l = 3
    · simp [endpoints,hl,height] at g
    simp only [endpoints, if_neg hl, height_mark H f c (show 3*d.val+l.val ≤ 9 by omega)] at g
    simp [height] at g
  rw [← h] at a
  exact (Nat.not_lt_zero _ a).elim

end SmallCover.Draft.Stars
