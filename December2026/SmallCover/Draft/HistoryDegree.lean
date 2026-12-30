import SmallCover.Draft.PriceDegree
import SmallCover.Draft.HistoryRuntime

/-! Explicitly dominate the cost of both history tables, fair tickets and adaptive bisection by a fixed polynomial. The exponent depends only on the lattice counter. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open History Lattice Ray
variable {I : Type} {x n t W L : I → ℕ}

theorem Major.history (F : Counter) (a : Major x n) (u : Major x t)
    (v : Major x W) (r : Major x L) :
    Major x (fun i => workBound F (n i) (t i) (W i) (L i)) ∧
    Major x (fun i => drawTime F (n i) (t i) (W i) (L i)) := by
  let c := Major.num x
  have param := ((c 39424).mul v).add (c 13184)
  have small := v.larger (param.add (c 1))
  have h := ((c 2).mul ((a.add ((c 3).mul u)).add (c 6))).add (c 1)
  have pc := (c 32).mul (h.pow 24)
  have bc := ((c 1024).mul ((a.add (c 7)).pow 3)).mul (h.pow 24)
  have ec := h.pow 8
  have cc := (c 4).mul ((((c 2).mul (a.add (c 12))).add (c 1)).pow 3)
  have rc := (c 8).add ((c 2).mul ec)
  have rw := r.larger (((c 256).mul v).add (c 84))
  have z := (c 4).mul (r.add (c 2))
  have money := (bc.add z).add u
  have reg := (((((a.add (c 12)).width small).add money).add rw).add ec).add (c 16)
  have blk := (((c 16384).mul (ec.add (c 1))).mul ((cc.add (c 1)).pow 4)).mul ((bc.add (c 1)).pow 2)
  have bi := (Major.counting F r rw rc).add (u.mul (((a.add (c 12)).arr small).add
    (reg.charge (blk.mul ((c 1).add ((c 2).mul (cc.pow 3)))))))
  have main := (((ec.arr (((c 64).mul v).add (c 21))).add
    (pc.mul ((a.add (c 6)).arr small))).add (reg.charge blk)).add (bc.mul bi)
  have tickets {g : I → ℕ} (p : Major x g) : Major x (fun i => ticketTime (g i)) :=
    (c 2).mul ((p.add (c 1)).charge ((c 8).mul (p.add (c 1))))
  exact ⟨main,((main.add (tickets money)).add (tickets z)).add (Major.select F r rw rc)⟩

end SmallCover.Draft.Scheme
