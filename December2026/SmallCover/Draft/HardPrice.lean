import SmallCover.Draft.HardResources
import SmallCover.Draft.IncidenceCost

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Scheme Logic.Stretch Ray
/-! A word here holds an index or an integer of polynomial magnitude.
Charge the full nested scans, even when an iteration stops early.
The model measures the loops of the algorithm, independent of how
Lean represents proofs, lists or arbitrarily large integers. -/

/-- Read the graph and allow duplicate elimination by pair scans.
The budget scan tests every grid address against each station.
At each station allow all pairs of vertices and a full edge scan for
every tested tile. The charge includes rejected candidate tiles. -/
def sourceOps (G : Source) :=
  (G.size+1)^2 + (120*kV G+41)^2*(kV G+1)^2 +
    (faceCap G+1)*(nV G+1)^2*(G.size+1)

/-- Insertion scans a list for every raw strip. Tree growth scans the
active strips against all strips, with a membership scan inside. -/
def barOps (a : ℕ) := (a+1)^2 + (a+1)^4

/-- The board contains at most N sites. For each site, computing
a successor takes four face scans. Testing all return times from all
starts uses at most N(N+1)^2 such steps. The lexicographic test,
second traversal and serialization are included. -/
def cycleOps (N f : ℕ) := 4*(f+1)*((N+1)+(N+1)^3+2*(N+1)^2) + (N+1)^2

def setup (G : Source) :=
  sourceOps G + barOps (barCap G) +
  cycleOps (sites (nV G) (kV G)) (faceCap G + 2*barCap G) + 1

def localOps (s : Mode) (G : Source) :=
  let H := prepare G
  let T := reduceGraph H.edges H.want
  let D := drawing s H.edges H.want
  let N := (Rim.nodes D.faces (radius H.order H.want)).card
  sourceOps G + barOps (T.faces.flatMap verticals).length +
    cycleOps (sites (nV G) (kV G)) D.faces.length + N

theorem local_bound (s : Mode) (G : Source) :
    localOps s G ≤ setup G + sites (nV G) (kV G) := by
  have a := raw_cap G
  have b := tables s G
  have c := nodes_bound (k:=kV G) s (prepare G).edges
  unfold localOps setup
  dsimp only
  apply Nat.add_le_add _ c
  apply le_trans _ (Nat.le_add_right _ 1)
  apply Nat.add_le_add
  · apply Nat.add_le_add_left
    unfold barOps
    gcongr <;> exact a
  · unfold cycleOps
    gcongr
    exact b

theorem preparation : Major Source.size setup := by
  let z := Major.num Source.size
  have n := Major.self Source.size
  have a : Major Source.size sourceOps :=
    (((n.add (z 1)).pow 2).add (block_cap.mul ((arity.add (z 1)).pow 2))).add
      (((emission.add (z 1)).mul ((vertices.add (z 1)).pow 2)).mul (n.add (z 1)))
  have b := bars.add (z 1)
  have v := sites_cap.add (z 1)
  have f := (emission.add ((z 2).mul bars)).add (z 1)
  have d := (((z 4).mul f).mul ((v.add (v.pow 3)).add ((z 2).mul (v.pow 2)))).add (v.pow 2)
  exact ((a.add ((b.pow 2).add (b.pow 4))).add d).add (z 1)

theorem charged (s : Mode) : Major Source.size (localOps s) :=
  (preparation.add sites_cap).mono (local_bound s)

/-- A nonmonotone computable factor need only be evaluated on a
bounded prefix. The outer exponent will be independent of k. -/
def envelope (f : ℕ → ℕ) (k : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) (f 0) (fun n a => a + f (n+1)) k

theorem envelope_bound (f : ℕ → ℕ) (h : m ≤ k) : f m ≤ envelope f k := by
  induction k with
  | zero =>
    rw [Nat.eq_zero_of_le_zero h]
    exact le_rfl
  | succ k ih =>
    change f m ≤ envelope f k + f (k+1)
    rcases h.eq_or_lt with rfl|l
    · exact Nat.le_add_left _ _
    exact (ih (Nat.le_of_lt_succ l)).trans (Nat.le_add_right _ _)

theorem compute_envelope {f : ℕ → ℕ} (cf : Computable f) : Computable (envelope f) := by
  have a := Primrec.nat_add.to_comp
  have hh : Computable₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.2 + f (p.1+1)) :=
    a.comp (Computable.snd.comp Computable.snd) (cf.comp
      (a.comp (Computable.fst.comp Computable.snd) (Computable.const 1)))
  exact Computable.nat_rec Computable.id (Computable.const (f 0)) hh

def price (f : ℕ → ℕ) (k : ℕ) := k+2 + envelope f (2*limit k)
theorem recursive_price {f : ℕ → ℕ} (cf : Computable f) : Computable (price f) := by
  have a := Primrec.nat_add.to_comp
  have b := Primrec.nat_mul.to_comp
  have p : Computable (fun k : ℕ => k+2) := a.comp Computable.id (Computable.const 2)
  have r : Computable limit :=
    computable_power (a.comp (b.comp (Computable.const 120) p) (Computable.const 41)) 2
  exact a.comp p ((compute_envelope cf).comp (b.comp (Computable.const 2) r))

end SmallCover.Draft.Mesh.Hardness

