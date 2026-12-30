import SmallCover.Draft.IncidenceCost
import SmallCover.Draft.SchemeInputs

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic.Stretch
set_option maxHeartbeats 2000000

open Density Exchange Finset Ray
variable {C : Type} [DecidableEq C] {N : Set (Finset C)} {d b r n : ℕ}

/-- Logical specification of arbitrary formulas. Only the exchange
sentences are invoked by the solver, through the priced binary translation. -/
def specification : DecisionProvider := fun N _ _ _ =>
  { ask := fun p A D => decide (satisfy (fun e => eval (database N) A e p) D)
    correct := by intros;exact decide_eq_true_iff }

namespace FixedClass
variable (F : FixedClass)

theorem sound [Fintype C] (N : Set (Finset C)) (d b : ℕ) (r : rankAtMost N d)
    (exp : Expansion N d) (A) (k : Shape b) (D) :
    (F.invoke N d b r exp A k D).val =
      (specification N d r exp).ask (query d k.1 k.2) A D := by
  have v := F.answer (Arc N d) (sparse r exp) d b k (paint N d A D)
  exact Bool.eq_iff_iff.mpr ((v.trans (translated r)).trans
    ((specification N d r exp).correct _ A D).symm)

def checker : ModelChecking where
  provide := specification
  factor := F.factor
  degree := F.degreeAll
  invoke := F.invoke
  correct := F.sound
  bound := F.total

theorem parameter (k : ℕ) :
    Computable fun t : ℕ × ℕ × ℕ => Scheme.paramCost F.checker t.1 t.2.1 t.2.2 ^ k := by
  have a := Primrec.nat_add.to_comp
  have m : Computable (fun t : ℕ × ℕ × ℕ => t.1) := Computable.fst
  have q : Computable (fun t : ℕ × ℕ × ℕ => t.2.1) := Computable.fst.comp Computable.snd
  have b : Computable (fun t : ℕ × ℕ × ℕ => t.2.2) := Computable.snd.comp Computable.snd
  have z := F.recursive.comp (computable_power (a.comp q (Computable.const 1)) 2) b
  exact computable_power (a.comp (a.comp (a.comp (a.comp m q) b) z) (Computable.const 2)) k

end FixedClass
end SmallCover.Draft.Logic.Stretch

