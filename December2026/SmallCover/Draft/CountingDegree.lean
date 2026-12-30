import SmallCover.Draft.CountingCost
import SmallCover.Draft.FixedDegree

/-! Uniform growth for the lattice subroutine and its adaptive unranking overhead. The dimension and counter exponent stay fixed as the requested precision changes. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Ray Lattice
variable {I : Type} {x f g l w r : I → ℕ}

theorem Major.charge (a : Major x f) (b : Major x g) :
    Major x (fun i => bitCharge (f i) (g i)) :=
  b.mul ((a.add (Major.num x 1)).pow 3)

theorem Major.counting (F : Counter) (u : Major x l) (a : Major x w) (b : Major x r) :
    Major x (fun i => cost F (l i) (w i) (r i)) :=
  (Major.num x F.C).mul (((b.add (Major.num x 10)).mul
    ((a.add u).add (Major.num x 2))).pow F.degree)

theorem Major.select (F : Counter) (u : Major x l) (a : Major x w) (b : Major x r) :
    Major x (fun i => unrankTime F (l i) (w i) (r i)) := by
  let c := Major.num x
  have s := (c 4).mul (u.add (c 2))
  exact (s.mul (Major.counting F u (a.larger (s.add (c 1))) (b.add (c 2)))).add
    ((((a.add s).add b).add (c 16)).charge (((c 128).mul (s.add (c 1))).mul (b.add (c 3))))

end SmallCover.Draft.Scheme
