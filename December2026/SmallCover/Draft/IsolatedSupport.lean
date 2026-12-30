import SmallCover.Draft.SupportSquares

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2200000

open Set Grid Events Exchange Density Relation

/-! The ordinary support theorem draws only the chosen vertices.
Extend it to all candidates by placing unused vertices strictly above
all the original vertices and segments. -/

variable {I : Type} [Fintype I] [DecidableEq I] {T : Finset I} {G : ↥T → ↥T → Prop}

def extendGraph (T : Finset I) (G : ↥T → ↥T → Prop) (i j : I) :=
  ∃ (u : i ∈ T) (v : j ∈ T), G ⟨i,u⟩ ⟨j,v⟩

variable (L : Lines G)

def high := (∑ i, |(L.p i).2|) + 1

omit [Fintype I] [DecidableEq I] in
theorem below (v : ↥T) : (L.p v).2 < high L := by
  have m := Finset.single_le_sum (f:=fun i => |(L.p i).2|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ v)
  unfold high
  exact ((le_abs_self _).trans m).trans_lt (by linarith)

def extendPoint (v : I) : Plane :=
  if h : v ∈ T then L.p ⟨v,h⟩ else (((Fintype.equivFin I v).val:ℝ),high L)

theorem extend_on {v : I} (h : v ∈ T) : extendPoint L v = L.p ⟨v,h⟩ := dif_pos h

theorem extend_inj : Function.Injective (extendPoint L) := by
  intro i j h
  unfold extendPoint at h
  split at h <;> split at h
  · exact congrArg Subtype.val (L.inj h)
  · rename_i a _
    exact ((below L ⟨i,a⟩).ne (congrArg Prod.snd h)).elim
  · rename_i _ a
    exact ((below L ⟨j,a⟩).ne (congrArg Prod.snd h.symm)).elim
  · exact (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective
      (R:=ℝ) (congrArg Prod.fst h)))

omit [Fintype I] [DecidableEq I] in
theorem under (i j : ↥T) {z : Plane} (h : z ∈ line (L.p i) (L.p j)) : z.2 < high L := by
  obtain ⟨t,⟨a,b⟩,rfl⟩ := h
  change (1-t)*(L.p i).2+t*(L.p j).2 < _
  have s := mul_le_mul_of_nonneg_left (below L i).le (sub_nonneg.mpr b)
  have r := mul_le_mul_of_nonneg_left (below L j).le a
  rcases a.eq_or_lt with e|e
  · rw [← e]; simpa using below L i
  nlinarith [mul_lt_mul_of_pos_left (below L j) e]

def extended : Lines (extendGraph T G) where
  p := extendPoint L
  inj := extend_inj L
  avoids := by
    rintro i j ⟨a,b,g⟩ k ne nf mem
    rw [extend_on L a,extend_on L b] at mem
    by_cases t : k ∈ T
    · rw [extend_on L t] at mem
      exact L.avoids _ _ g _ (fun e => ne (congrArg Subtype.val e))
        (fun e => nf (congrArg Subtype.val e)) mem
    have q := under L _ _ mem
    simp [extendPoint,t] at q
  dis := by
    rintro i j k l ⟨a,b,g⟩ ⟨c,d,h⟩ ik il jk jl
    rw [extend_on L a,extend_on L b,extend_on L c,extend_on L d]
    exact L.dis _ _ _ _ g h (fun e => ik (congrArg Subtype.val e))
      (fun e => il (congrArg Subtype.val e)) (fun e => jk (congrArg Subtype.val e))
      (fun e => jl (congrArg Subtype.val e))

omit [Fintype I] [DecidableEq I] in
theorem lift_route {P : I → Prop} {u v : ↥T}
    (h : ReflTransGen (fun a b => G a b ∧ P b.val) u v) :
    ReflTransGen (fun a b => extendGraph T G a b ∧ b ∈ T ∧ P b) u.val v.val := by
  induction h with
  | refl => exact .refl
  | @tail x y _ s ih => exact .tail ih ⟨⟨x.property,y.property,s.1⟩,y.property,s.2⟩

end SmallCover.Draft.Scheme.Citations

