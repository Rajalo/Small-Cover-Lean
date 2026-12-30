import SmallCover.Draft.HardSource
import SmallCover.Draft.FixedDegree

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Scheme
/-! Uniform estimates for the actual edge-list sizes and coordinates.
The graph is explicit, including its isolated vertices. The input scale
is order plus list length plus two. It is enough to charge large
parameters separately for the initial comparison. -/

def nV (G : Source) := max (prepare G).order 4
def kV (G : Source) := (prepare G).want
def capacity (G : Source) := sizeMax (nV G) (kV G)
def faceCap (G : Source) := emittedBound (nV G) (kV G)
def barCap (G : Source) := faceCap G * (2*coord (nV G) (kV G))

theorem vertices : Major Source.size nV :=
  (Major.input (fun G => (prepare_limits G).1)).larger (Major.num _ 4)

theorem arity : Major Source.size kV :=
  Major.input fun G => (prepare G).upper.trans (prepare_limits G).1

theorem block_cap : Major Source.size (fun G => (120*kV G+41)^2) :=
  ((((Major.num _ 120).mul arity).add (Major.num _ 41))).pow 2

theorem count_cap : Major Source.size (fun G => countBlocks (kV G)) :=
  block_cap.mono (fun G => by rw [countBlocks_eq]; exact budget _)

theorem sides : Major Source.size (fun G => 2*nV G*nV G) :=
  ((Major.num _ 2).mul vertices).mul vertices

theorem coordinates : Major Source.size (fun G => coord (nV G) (kV G)) := by
  let c := Major.num Source.size
  have r := (((c 2).mul ((c 40).mul arity)).add (c 22)).mul sides
  exact (((c 8).mul block_cap).mul r).add (c 1)

theorem sites_cap : Major Source.size (fun G => sites (nV G) (kV G)) := by
  let c := Major.num Source.size
  exact (((c 2).mul ((c 8).mul coordinates)).add (c 1)).pow 2

theorem volume : Major Source.size capacity := by
  let c := Major.num Source.size
  have s := (c 8).mul ((((c 8).mul block_cap).mul sides).add (c 2))
  exact ((s.add ((c 8).mul coordinates)).add sites_cap).add (sites_cap.pow 2)

theorem emission : Major Source.size faceCap := by
  let c := Major.num Source.size
  have f : Major Source.size (fun G => frameBound (nV G) (kV G)) :=
    (c 8).add ((((c 4).mul (((c 120).mul arity).add (c 40))).add (c 4)).mul
      ((c 6).add ((c 2).mul vertices)))
  have x : Major Source.size (fun G => crossBound (nV G)) :=
    ((((vertices.add (c 1)).pow 4).add (vertices.pow 2))).add ((c 1000).mul (vertices.add (c 1)))
  exact arity.mul (arity.mul ((f.add f).add x))

theorem bars : Major Source.size barCap :=
  emission.mul ((Major.num _ 2).mul coordinates)

theorem raw_cap (G : Source) :
    let T := reduceGraph (prepare G).edges (kV G)
    (T.faces.flatMap verticals).length ≤ barCap G := by
  intro T
  refine (raw_size T.faces (input_inside (prepare G).edges (prepare G).lower)).trans ?_
  rw [coord_eq,show ∀ a : ℕ, ((2:ℤ)*a).toNat = 2*a by intro a;omega]
  exact Nat.mul_le_mul_right _ (emitted_size _)

theorem tables (s : Mode) (G : Source) :
    (drawing s (prepare G).edges (kV G)).faces.length ≤ faceCap G + 2*barCap G := by
  cases s with
  | connected => exact (emitted_size _).trans (Nat.le_add_right _ _)
  | disco =>
    have b := simple_size (prepare G).edges (prepare G).lower
    unfold stripBound at b
    rw [coord_eq,show ∀ a : ℕ, ((2:ℤ)*a).toNat = 2*a by intro a;omega] at b
    exact b.trans (Nat.le_add_left _ _)

theorem record_size (s : Mode) (G : Source) : small (target s G).1 (capacity G) :=
  serialization s (prepare G).edges (prepare G).lower

end SmallCover.Draft.Mesh.Hardness
