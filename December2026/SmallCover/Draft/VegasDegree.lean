import SmallCover.Draft.VegasPrice

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

open Scheme
/-! The exponent depends on the four-dimensional counter only.
Use the final coordinate of Size4 for the comparison cover size. -/
theorem degree (F : Counter) :
    ∃ d : ℕ, ∀ n B k, allocation F n B k ≤ (n+B+k+2)^d := by
  have a : Major length Size4.n := Major.input fun i => by unfold length; omega
  have z : Major length Size4.B := Major.input fun i => by unfold length; omega
  have k : Major length Size4.W := Major.input fun i => by unfold length; omega
  let c := Major.num length
  have r : Major length (fun i => rate i.n) :=
    ((c 256).mul ((c 32).add ((c 4).mul (a.add (c 2))))).mono fun i => rate_bound _
  have l : Major length (fun i => localBudget i.n) := (c 32).mul ((a.add (c 7)).pow 3)
  have q := precision_polynomial
  have j := r.mul l
  have b := ((c 28).mul z).add (c 8)
  have w := ((c 616).mul (b.larger (q.add (c 1)))).add (c 248)
  have v := b.larger (((z.add (c 1)).larger q).add (c 1))
  have h := a.add ((c 6).mul (j.add (c 1)))
  have cell := (c 4).mul ((((c 2).mul h).add (c 1)).pow 3)
  have e := (h.arr v).add ((h.width v).charge (((c 4096).mul (h.add (c 1))).mul
    ((cell.add (c 1)).pow 4)))
  have s := setup_degree a z
  have g : Major length (fun i => checkFee i.n i.B) := (s.2.add (c 1)).mul e
  have o : Major length (fun i => limit i.n i.B) :=
    ((c 8).mul l).mul ((((c 10).add ((c 3).mul (a.add (c 7)))).add ((c 4).mul q)).add (c 1))
  obtain ⟨d,f⟩ := overall_degree F
  have y : Major length (fun i => drawFee F i.n i.B) := by
    apply ((o.add (c 1)).mul (((((a.add o).add z).add w).add (c 2)).pow d)).mono
    intro i
    let U := (i.n + limit i.n i.B + i.B + size i.n i.B + 2)^d
    have bound (t) (m : t ∈ Finset.range (limit i.n i.B+1)) :
        overall F i.n t i.B (size i.n i.B) ≤ U := by
      have p : t ≤ limit i.n i.B := Nat.le_of_lt_succ (Finset.mem_range.mp m)
      apply (f _ _ _ _).trans
      unfold U; gcongr
    simpa only [Finset.sum_const,Finset.card_range,smul_eq_mul] using Finset.sum_le_sum bound
  have p := g.add ((j.add (c 1)).mul y)
  have sc := (((c 2).mul k).add (c 2)).pow 3
  have ini := s.1.add (((sc.add (c 1)).mul (l.add (c 1))).mul ((g.add y).add (c 1)))
  have tr := (((c 8).mul k).mul l).mul ((c 2).mul o)
  obtain ⟨u,t⟩ := ini.add (tr.mul p)
  exact ⟨u, fun n B K => t ⟨n,0,B,K⟩⟩

end SmallCover.Draft.Vegas

