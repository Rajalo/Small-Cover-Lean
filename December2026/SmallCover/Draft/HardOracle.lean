import SmallCover.Draft.HardPrice

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Scheme Ray
/-! The solver sees only the cyclic boundary lists, their common
denominator and the query parameter. Costed algorithms use the same
word-operation convention as the other reductions. -/

abbrev Oracle (α : Type) := Rim.Outline → ℕ → Run α

def uniformTime {α : Type} (s : Mode) (R : Oracle α) :=
  ∃ (f : ℕ → ℕ) (d : ℕ), Computable f ∧
    ∀ b r n, validInput s b → 0 < r → small b n → (R b r).work ≤ f r * (n+2)^d

def decides (s : Mode) (t : Task) (R : Oracle Bool) :=
  ∀ b k, validInput s b → 0 < k → ((R b k).val = true ↔ yes s t (Rim.decode b) k)

def approximates (s : Mode) (t : Task) (R : Oracle ℕ) :=
  ∀ b r, validInput s b → 0 < r →
    let c := (R b r).val
    plan s t (Rim.decode b) c ∧
    ∀ n, plan s t (Rim.decode b) n → (c:ℝ) ≤ (1+1/(r:ℝ))*n

def testsClique (A : Source → Run Bool) :=
  (∀ G, (A G).val = true ↔ G.hit) ∧
  ∃ (f : ℕ → ℕ) (d : ℕ), Computable f ∧
    ∀ G, (A G).work ≤ f G.want * (G.size+2)^d

/-- One call, with the charge for the initial binary size test and the
final Boolean comparison. The term k+1 covers even a unary encoding. -/
def useOnce {α : Type} (s : Mode) (R : Oracle α) (r : ℕ → ℕ)
    (answer : ℕ → α → Bool) (G : Source) : Run Bool :=
  let z := target s G
  let reply := R z.1 (r z.2)
  ⟨answer z.2 reply.val, G.want + 1 + localOps s G + reply.work + 1⟩

variable {s : Mode} {t : Task} {α : Type} {R : Oracle α}

theorem input_parameter (s : Mode) (G : Source) :
    validInput s (target s G).1 ∧ 0 < (target s G).2 ∧ (target s G).2 ≤ limit G.want := by
  obtain ⟨a,b,c,_⟩ := transfer s .cover (by intro _ h;cases h) G
  exact ⟨a,b,c⟩

theorem uniform_client (time : uniformTime s R) {r : ℕ → ℕ}
    (range : ∀ k, 0 < k → 0 < r k ∧ r k ≤ 2*k) (answer : ℕ → α → Bool) :
    ∃ (f : ℕ → ℕ) (d : ℕ), Computable f ∧ ∀ G,
      (useOnce s R r answer G).work ≤ f G.want * (G.size+2)^d := by
  obtain ⟨f,d,cf,cost⟩ := time
  have c := Major.num Source.size
  have term := ((charged s).add (c 2)).add ((volume.add (c 2)).pow d)
  obtain ⟨e,bound⟩ := term
  refine ⟨price f,e,recursive_price cf,?_⟩
  intro G
  let z := target s G
  let a := envelope f (2*limit G.want)
  let w := (G.size+2)^e
  have w1 : 1 ≤ w := Nat.one_le_pow e _ (by omega)
  have v := bound G
  have q : localOps s G + 2 + (capacity G+2)^d ≤ w := v
  obtain ⟨p,hK,hB⟩ := input_parameter s G
  have y : (R z.1 (r z.2)).work ≤ a*w := by
    apply (cost z.1 _ _ p (range _ hK).1 (record_size s G)).trans
    apply Nat.mul_le_mul
    · apply envelope_bound
      exact (range _ hK).2.trans (Nat.mul_le_mul_left _ hB)
    · omega
  have l : (G.want+1)*1 ≤ (G.want+1)*w := Nat.mul_le_mul_left _ w1
  change G.want + 1 + localOps s G + (R z.1 (r z.2)).work + 1 ≤ (G.want+2+a)*w
  rw [add_mul,show G.want+2 = (G.want+1)+1 by omega,add_mul,one_mul]
  omega

def decideClique (s : Mode) (R : Oracle Bool) := useOnce s R id (fun _ x => x)
def approximateClique (s : Mode) (R : Oracle ℕ) :=
  useOnce s R (fun k => 2*k) (fun k c => decide (c ≤ k))

theorem decision_client (prior : needsPrior s t) {D : Oracle Bool}
    (ok : decides s t D) (cost : uniformTime s D) : testsClique (decideClique s D) := by
  refine ⟨?_,uniform_client cost (r:=id) (fun k hk => ⟨hk,by simp;omega⟩) _⟩
  intro G
  obtain ⟨p,h,_,w⟩ := transfer s t prior G
  exact (ok _ _ p h).trans w

theorem threshold {b : Rim.Outline} {D : Oracle ℕ} (ok : approximates s t D)
    (p : validInput s b) (h : 0 < k) :
    (D b (2*k)).val ≤ k ↔ yes s t (Rim.decode b) k := by
  obtain ⟨feasible,quality⟩ := ok b (2*k) p (by omega)
  refine ⟨fun z => ⟨_,z,feasible⟩,?_⟩
  rintro ⟨l,g,m⟩
  by_contra! bad
  have a := quality l m
  push_cast at a
  exact (not_le_of_gt bad) ((exact_side_decision h (g.trans bad.le) a).mpr g)

/-- Corollary 30 as a uniform implication, including all four variants.
The exponent does not depend on the input, budget, or tolerance. -/
theorem eptas_client (prior : needsPrior s t) {D : Oracle ℕ}
    (ok : approximates s t D) (cost : uniformTime s D) : testsClique (approximateClique s D) := by
  refine ⟨?_,uniform_client cost (r:=fun k => 2*k) (fun k hk => ⟨Nat.mul_pos (by decide : 0 < 2) hk,le_rfl⟩) _⟩
  intro G
  obtain ⟨p,h,_,w⟩ := transfer s t prior G
  exact decide_eq_true_iff.trans ((threshold ok p h).trans w)

end SmallCover.Draft.Mesh.Hardness

