import SmallCover.Draft.CountingDegree
import SmallCover.Draft.FaceCharge

/-! The event arrangement, pricing and output loop have one uniform polynomial degree in the displayed arguments. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Ray Reuse Lattice
open Reuse.Template
variable {I : Type} {x j L W K U : I → ℕ}

theorem Major.ev (a : Major x j) : Major x (fun i => events (j i)) :=
  ((((Major.num x 2).mul a).add (Major.num x 1)).pow 4)
theorem Major.keys (a : Major x j) : Major x (fun i => keyCap (j i)) :=
  (Major.num x 4).mul ((((Major.num x 2).mul a.ev).add (Major.num x 1)).pow 3)
theorem Major.constraints (a : Major x j) : Major x (fun i => rowCap (j i)) :=
  (Major.num x 4).add ((Major.num x 2).mul a.ev)
theorem Major.width (a : Major x j) (b : Major x W) :
    Major x (fun i => fmWidth (j i) (W i)) :=
  ((Major.num x 10000).mul (b.add (Major.num x 1))).add
    ((Major.num x 256).mul (a.add (Major.num x 1)))

theorem Major.arr (a : Major x j) (b : Major x W) :
    Major x (fun i => arrangementTime (j i) (W i)) := by
  let c := Major.num x
  have h := ((c 2).mul a).add (c 1)
  have v := ((((c 12).mul a).mul (h.pow 3)).add ((c 4).mul (h.pow 3))).add (c 1)
  exact (a.width b).charge (v.mul ((c 4096).mul (h.pow 8)))

theorem Major.shift (F : Counter) (a : Major x j) (l : Major x L) (b : Major x W)
    (k : Major x K) (u : Major x U) :
    Major x (fun i => shiftTime F (j i) (L i) (W i) (K i) (U i)) := by
  let c := Major.num x
  have w := l.larger ((c 4).mul b)
  have extra : Major x (fun i => overhead (j i) (L i) (W i) (K i)) :=
    ((((a.ev.width b).add l).add k).add (c 1)).charge
      ((((c 4096).mul (a.ev.add (c 1))).mul (a.keys.add (c 1))).mul ((k.add (c 1)).pow 2))
  exact (((a.ev.arr b).add extra).add (a.keys.mul (Major.counting F l w a.constraints))).add
    (a.keys.mul ((Major.select F l w a.constraints).add u))

end SmallCover.Draft.Scheme
