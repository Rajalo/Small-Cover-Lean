import SmallCover.Draft.SweepExponent
import SmallCover.Draft.PriceDegree
import SmallCover.Draft.ExpandRecords

/-! Polynomial input exponent for all shifts, the price comparisons, and one expansion step. These statements are independent of the local optimization algorithm. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open Reuse.Template
variable {I : Type} {x n B M q K U : I → ℕ}

theorem Major.common (F : Counter) (a : Major x n) (l : Major x B) (m : Major x M) (z : Major x q)
    (k : Major x K) (u : Major x U) :
    Major x (fun i => wholeTime F (n i) (B i) (M i) (q i) (K i) (U i) +
      perJob F (linesSize (n i) (M i) (q i)) (B i+M i+2) (eventWidth (B i) (M i) (q i))) := by
  let c := Major.num x
  have j : Major x (fun i => linesSize (n i) (M i) (q i)) :=
    a.add ((c 2).mul (((m.mul z).add ((c 2).mul z)).add (c 1)))
  have L := (l.add m).add (c 2)
  have w : Major x (fun i => eventWidth (B i) (M i) (q i)) :=
    ((c 16).mul ((((((c 12).mul l).add ((c 4).mul m)).add (m.mul z)).add
      ((c 2).mul z)).add (c 16))).add (c 5)
  have len := ((j.keys.add ((c 4).mul (L.add (c 2)))).add k).add (c 1)
  have cp := len.charge ((c 8).mul ((m.pow 2).add (c 1)))
  have all := ((m.pow 2).mul (Major.shift F j L w k u)).add cp
  have emit := (((L.add w).add j.ev).add (c 1)).charge ((c 16).mul (j.ev.add (c 1)))
  exact all.add ((Major.select F L (L.larger ((c 4).mul w)) j.constraints).add emit)

structure Input where
  n : ℕ
  B : ℕ
  M : ℕ
  q : ℕ
  m : 0 < M
  z : 0 < q
  b : ℕ

def sumCost (F : Counter) (i : Input) (K U : ℕ) :=
  wholeTime F i.n i.B i.M i.q K U +
    perJob F (linesSize i.n i.M i.q) (i.B+i.M+2) (eventWidth i.B i.M i.q)

def dsBase (i : Input) := (i.n+i.B+1)*2^(i.M*i.q^2)

theorem ds_growth (F : Counter) : ∃ d : ℕ, ∀ i : Input,
    sumCost F i ((i.M*i.q+i.q)^2) (tileTime i.n (placeWidth i.B i.M) (i.M*i.q) i.q) ≤
      2^(d*(i.M*i.q^2)) * (3*(i.n+i.B+1))^d := by
  let x := dsBase
  let c := Major.num x
  have y : Major x (fun i => i.n+i.B+1) :=
    Major.input fun _ => Nat.le_mul_of_pos_right _ (by positivity)
  have e : Major x (fun i => 2^(i.M*i.q^2)) :=
    Major.input fun _ => Nat.le_mul_of_pos_left _ (by positivity)
  have g : Major x (fun i => i.M*i.q^2) := e.mono fun _ => Nat.lt_two_pow_self.le
  have m : Major x Input.M := g.mono fun i => Nat.le_mul_of_pos_right _ (pow_pos i.z 2)
  have z : Major x Input.q := g.mono fun i => (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ i.m)
  have a : Major x Input.n := y.mono fun i => by omega
  have l : Major x Input.B := y.mono fun i => by omega
  have w := (l.add ((c 2).mul m)).add (c 3)
  have t : Major x (fun i => tileTime i.n (placeWidth i.B i.M) (i.M*i.q) i.q) := by
    have u : Major x (fun i => uniformTime i.n (placeWidth i.B i.M) i.M i.q) := by
      have p := ((c (41000000*30000^3)).mul (e.pow 31)).mul (((a.add w).add (c 1)).pow 31)
      apply p.mono
      intro i
      rw [uniformTime,show 31*i.M*i.q^2=i.M*i.q^2*31 by ring,pow_mul 2 (i.M*i.q^2)]
      exact le_rfl
    exact u.mono fun i => tile_exponent _ _ i.m i.z
  obtain ⟨d,b⟩ := Major.common F a l m z (((m.mul z).add z).pow 2) t
  refine ⟨d,fun i => (b i).trans ?_⟩
  rw [mul_comm d,pow_mul,← mul_pow]
  apply Nat.pow_le_pow_left
  have p : 1 ≤ (2:ℕ)^(i.M*i.q^2) := by exact one_le_pow₀ (by decide)
  unfold x dsBase
  nlinarith [Nat.zero_le ((i.n+i.B)*2^(i.M*i.q^2))]

end SmallCover.Draft.Scheme
