import SmallCover.Draft.TubePath

/-! Lemma 17. Recovering atoms from disjoint oriented shells. The chamber graph need not be supplied as a tree. Single-shell separation plus connectivity implies a unique entering shell for every bounded chamber. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Relation Set
variable {S C : Type}
structure Separation (S C : Type) where
  outside : C
  inner : S → C
  outer : S → C
  bounded : S → C → Prop
  ext : ∀ s, ¬bounded s outside
  yes : ∀ s, bounded s (inner s)
  no : ∀ s, ¬bounded s (outer s)
  same : ∀ s t, s ≠ t → (bounded s (inner t) ↔ bounded s (outer t))

variable (D : Separation S C)
def step (x y : C) := ∃ s, (x = D.outer s ∧ y = D.inner s) ∨ (x = D.inner s ∧ y = D.outer s)
def Accessible := ∀ x, ReflTransGen (step D) D.outside x

theorem propagate_sides {p : C → Prop} (h : Accessible D) (base : p D.outside)
    (eq : ∀ s, p (D.inner s) ↔ p (D.outer s)) (x) : p x := by
  induction h x with
  | refl => exact base
  | tail _ g ih =>
    obtain ⟨s,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := g
    · exact (eq s).mpr ih
    · exact (eq s).mp ih

theorem unique_parent (h : Accessible D) : Function.Injective D.inner := by
  intro s t eq
  by_contra ne
  let p := fun x => ¬D.bounded s x ∧ ¬D.bounded t x
  have inv (k : S) : p (D.inner k) ↔ p (D.outer k) := by
    by_cases sk : s = k
    · subst k
      have u : D.bounded t (D.outer s) := (D.same t s (Ne.symm ne)).mp (by rw [eq]; exact D.yes _)
      exact iff_of_false (fun g => g.1 (D.yes s)) (fun g => g.2 u)
    by_cases tk : t = k
    · subst k
      have u : D.bounded s (D.outer t) := (D.same s t ne).mp (by rw [← eq]; exact D.yes _)
      exact iff_of_false (fun g => g.2 (D.yes t)) (fun g => g.1 u)
    exact and_congr (not_congr (D.same _ _ sk)) (not_congr (D.same _ _ tk))
  exact (propagate_sides D (p:=p) h ⟨D.ext _,D.ext _⟩ inv (D.inner s)).1 (D.yes _)

theorem has_parent (h : Accessible D) (c : C) (hc : c ≠ D.outside) : ∃ s, D.inner s = c := by
  by_contra! missing
  let p := fun x => x ≠ c ∧ ∀ k, D.outer k = c → ¬D.bounded k x
  have inv (s) : p (D.inner s) ↔ p (D.outer s) := by
    by_cases e : D.outer s = c
    · exact iff_of_false (fun g => g.2 s e (D.yes s)) (fun g => g.1 e)
    constructor
    · exact fun g => ⟨e,fun k hk => (not_congr
        (D.same k s (by rintro rfl; contradiction))).mp (g.2 _ hk)⟩
    · exact fun g => ⟨missing s,fun k hk => (not_congr
        (D.same k s (by rintro rfl; contradiction))).mpr (g.2 _ hk)⟩
  exact (propagate_sides D (p:=p) h ⟨Ne.symm hc,fun _ _ => D.ext _⟩ inv c).1 rfl

/-- Material chambers and shells positively oriented with respect
to the bounded side correspond one to one. -/
theorem shell_bijection (h : Accessible D) {material : C → Prop}
    (unbounded : ¬material D.outside) (positive : S → Prop)
    (orientation : ∀ s, positive s ↔ material (D.inner s)) :
    Function.Bijective (fun s : {s // positive s} =>
      (⟨D.inner s,(orientation s).mp s.property⟩ : {c // material c})) := by
  constructor
  · intro x y e
    exact Subtype.ext (unique_parent D h (congrArg (fun z => z.val) e))
  · intro c
    have ne : c.val ≠ D.outside := fun eq => unbounded (eq ▸ c.property)
    obtain ⟨s,es⟩ := has_parent D h c ne
    exact ⟨⟨s,(orientation s).mpr (by rw [es]; exact c.property)⟩,Subtype.ext es⟩

theorem face_is_outer (s : S) {material : C → Prop} {x : C}
    (incident : x = D.inner s ∨ x = D.outer s)
    (inside : material x) (escape : ¬D.bounded s x → False) :
    x = D.inner s ∧ material (D.inner s) := by
  have e := incident.resolve_right (fun g => escape (g.symm ▸ D.no s))
  exact ⟨e,e ▸ inside⟩

/-- No path-perturbation assumption is needed to prove accessibility.
The finite closed chamber closures cover space. Every intersection
of two different closures is on their common shell. -/
theorem dual_connected [Fintype C] (K : C → Set Stars.Space)
    (cl : ∀ i, IsClosed (K i)) (ne : ∀ i, (K i).Nonempty) (all : (⋃ i, K i) = univ)
    (touch : ∀ i j, (K i ∩ K j).Nonempty → i ≠ j → step D i j) :
    Accessible D := by
  let p := ReflTransGen (step D) D.outside
  let L (q : C → Prop) := ⋃ i ∈ Finset.univ.filter q, K i
  have closed (q) : IsClosed (L q) := isClosed_biUnion_finset fun i _ => cl i
  have mem (q) (x) : x ∈ L q ↔ ∃ i, q i ∧ x ∈ K i := by simp [L]
  intro y
  by_contra bad
  let q := fun i => ¬p i
  have sub : univ ⊆ L p ∪ L q := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, K i by rw [all]; exact hx)
    by_cases g : p i
    · exact .inl ((mem p x).mpr ⟨i,g,hi⟩)
    exact .inr ((mem q x).mpr ⟨i,g,hi⟩)
  obtain ⟨x,hx⟩ := ne D.outside
  obtain ⟨z,hz⟩ := ne y
  obtain ⟨w,_,a,b⟩ := isPreconnected_closed_iff.mp isPreconnected_univ _ _
    (closed p) (closed q) sub ⟨x,mem_univ _,(mem p x).mpr ⟨_,.refl,hx⟩⟩
    ⟨z,mem_univ _,(mem q z).mpr ⟨_,bad,hz⟩⟩
  obtain ⟨i,hi,wi⟩ := (mem p w).mp a
  obtain ⟨j,hj,wj⟩ := (mem q w).mp b
  exact hj (hi.tail (touch _ _ ⟨_,wi,wj⟩ (fun e => hj (e ▸ hi))))

end SmallCover.Draft.Clip
