import Mathlib.Computability.Partrec
import SmallCover.Draft.IncidenceProjection

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- One fixed expansion bound independent of the rank and of the query. -/
def cap (r : ℕ) := ⌈3*Real.exp 1⌉₊ * ((2*(2*r+1)+1)*(2*r+1)+1)
def bound (r : ℕ) := cap r + (2*r+3)
def Sparse {X : Type} (R : X → X → Prop) :=
  ∀ (V E : Type) [DecidableEq V] [Fintype V] [Fintype E] (r : ℕ) (_ : Model R V E r),
    Fintype.card E ≤ bound r * Fintype.card V

theorem effective : Computable bound := by
  unfold bound cap
  have a := Primrec.nat_add.to_comp
  have m := Primrec.nat_mul.to_comp
  exact a.comp (m.comp (Computable.const _) (a.comp (m.comp
    (a.comp (m.comp (Computable.const _) (a.comp
      (m.comp (Computable.const _) Computable.id) (Computable.const _))) (Computable.const _))
    (a.comp (m.comp (Computable.const _) Computable.id) (Computable.const _))) (Computable.const _)))
    (a.comp (m.comp (Computable.const _) Computable.id) (Computable.const _))

variable [Fintype C] {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]

theorem large (exp : Expansion N d) (H : Model (Arc N d) V E r) :
    Fintype.card H.Edge ≤ cap r * Fintype.card V := by
  by_cases a : Nonempty H.Edge
  · obtain ⟨e⟩ := a
    obtain ⟨n,p,t⟩ := H.path e.val
    have z := separation (Or.inl e.property.1) (Or.inl e.property.2)
      (fun g => H.distinct e.val (H.inj g)) t
    have u := exp H.Core H.Edge _ H.minor
    have k : Fintype.card H.Core ≤ Fintype.card V :=
      Fintype.card_le_of_injective _ (Subtype.val_injective)
    have v : d ≤ 2*r+1 := by omega
    have y : (Fintype.card H.Edge : ℝ) ≤ (↑(cap r * Fintype.card V) : ℝ) := by
      apply u.trans
      unfold cap
      simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      have c := Nat.le_ceil (3*Real.exp 1)
      gcongr
      exact_mod_cast v
    exact_mod_cast y
  rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp a)]
  exact Nat.zero_le _

theorem sparse (rank : rankAtMost N d) (exp : Expansion N d) : Sparse (Arc N d) := by
  intro V E _ _ _ r H
  let P := fun e => candidate (H.branch (H.src e)) ∧ candidate (H.branch (H.dst e))
  have h : Fintype.card H.Edge = (univ.filter P).card := Fintype.card_subtype P
  have k : Fintype.card E ≤ Fintype.card H.Edge + H.other.card := by
    rw [h,← card_univ]
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro e m
    by_cases a : P e
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨m,a⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨m,a⟩))
  apply k.trans
  rw [bound,add_mul]
  exact Nat.add_le_add (large exp H) ((H.small rank).trans_eq (mul_comm _ _))

end SmallCover.Draft.Logic.Stretch


