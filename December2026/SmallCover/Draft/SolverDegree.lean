import SmallCover.Draft.CountingDegree
import SmallCover.Draft.ShiftHeights

/-! The degree of the connected solver is independent of q, M, and the allowed number b of deletions. The model-checking coefficient enters as a separate input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
open DistrictData
variable {I : Type} {x n B M q b u m : I → ℕ}

theorem Major.db (t : Major x u) (a : Major x m) (v : Major x n) (z : Major x q) :
    Major x (fun i => databaseBound (u i) (m i) (n i) (q i)) := by
  let c := Major.num x
  have C := (((t.add a).add v).add ((c 2).mul z)).add (c 1)
  have l := t.add (c 1)
  have d := a.mul t
  have g : Major x (fun i => compares (u i) (m i) (m i*u i) (m i*u i)) :=
    ((((l.pow 2).mul (a.add (c 1))).add ((d.pow 2).mul l)).add ((t.mul d).mul l)).add
      (((t.pow 2).mul ((d.add (c 1)).pow 2)).mul l)
  exact (C.add (c 64)).charge (((c 128).mul (C.pow 3)).mul
    (((c 1).add (d.mul (t.mul ((c 2).mul (t.pow 3))))).add g))

theorem Major.localFO (mc : ModelChecking) (t : Major x u) (g : Major x M) (z : Major x q)
    (h : Major x b) (a : Major x (fun i => mc.factor ((q i+1)^2) (b i))) :
    Major x (fun i => connectedBudget mc (M i) (q i) (b i) (u i)) := by
  let c := Major.num x
  have w := g.mul z
  have slots := (w.add z).pow 2
  have v := t.mul slots
  have d := (z.add (c 1)).pow 2
  have calls := (v.add (c 1)).mul (((h.add (c 1)).pow 2).add (((c 2).mul h).mul v))
  have base := ((v.add t).add d).add h
  have p := a.mul (((v.add t).add (c 1)).pow mc.degree)
  have e := (base.add (c 16)).charge ((c 128).mul ((base.add (c 1)).pow 5))
  exact (t.db slots w z).add (calls.mul (p.add e))

variable {Polygon : Set XY → Prop}
theorem Major.tiles (O : LineOverlay Polygon) (a : Major x n) (l : Major x B)
    (g : Major x M) (z : Major x q) :
    Major x (fun i => overlayBound O (n i) (localBits (placeWidth (B i) (M i)) (q i))
      (M i*q i) (q i)) := by
  let c := Major.num x
  have w := (l.add ((c 2).mul g)).add (c 3)
  have h := z.add ((w.add w).add (c 1))
  have j := g.mul z
  exact (c O.C).mul (((((a.add h).add ((j.add ((c 2).mul z)).add (c 1))).add
    (j.add z)).add (c 1)).pow O.degree)

theorem Major.localTime (O : LineOverlay Polygon) (mc : ModelChecking)
    (a : Major x n) (l : Major x B) (g : Major x M) (z : Major x q) (h : Major x b)
    (f : Major x (fun i => mc.factor ((q i+1)^2) (b i))) :
    Major x (fun i => connectedTime O mc (n i) (placeWidth (B i) (M i)) (M i) (q i) (b i)) := by
  let c := Major.num x
  have w := (l.add ((c 2).mul g)).add (c 3)
  have y := z.add ((w.add w).add (c 1))
  have u := Major.tiles O a l g z
  have size := ((y.add (g.mul z)).add z).add (c 64)
  have charge := size.charge ((c 64).mul (((a.add (g.mul z)).add ((c 2).mul z)).add (c 1)))
  exact (charge.add u).add (Major.localFO mc u g z h f)

end SmallCover.Draft.Scheme
