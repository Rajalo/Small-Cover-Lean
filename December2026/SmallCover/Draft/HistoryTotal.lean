import SmallCover.Draft.InputTariff
import SmallCover.Draft.HistoryDegree

/-! Uniform polynomial bound with the actual (possibly very large) denominator of the code space. Charge even a full table scan for each operation of the history routine. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
open Scheme History

def precision (n B : ℕ) := localCandidateExponent n (localBudget n) (27*B+5)
def bits (B W : ℕ) := max (27*B+5) W
def overall (F : Counter) (n t B W : ℕ) :=
  let V := bits B W
  let L := precision n B
  prepareTime n B + (reading n+1) * (workBound F n (t+1) V L + drawTime F n t V L)
structure Size4 where
  n : ℕ
  t : ℕ
  B : ℕ
  W : ℕ
def length (s : Size4) := s.n+s.t+s.B+s.W
theorem precision_polynomial : Major length (fun i => precision i.n i.B) := by
  let c := Major.num length
  have a : Major length Size4.n := Major.input fun i => by unfold length; omega
  have z : Major length Size4.B := Major.input fun i => by unfold length; omega
  have b := ((c 27).mul z).add (c 5)
  have k := (c 32).mul ((a.add (c 7)).pow 3)
  have m := a.add ((c 6).mul (k.add (c 1)))
  have d := (c 3).mul k
  have e := (((c 2).mul ((((c 2).mul m).add (c 1)).pow 8)).add ((c 2).mul d)).add (c 2)
  exact (d.add (c 1)).mul (((d.add (c 1)).add e).add ((c 2).mul (((c 8).mul b).add (c 7))))

theorem overall_degree (F : Counter) :
    ∃ d : ℕ, ∀ n t B W, overall F n t B W ≤ (n+t+B+W+2)^d := by
  have a : Major length Size4.n := Major.input fun i => by unfold length; omega
  have t : Major length Size4.t := Major.input fun i => by unfold length; omega
  have z : Major length Size4.B := Major.input fun i => by unfold length; omega
  have w : Major length Size4.W := Major.input fun i => by unfold length; omega
  let c := Major.num length
  have v := (((c 27).mul z).add (c 5)).larger w
  have g := (Major.history F a (t.add (c 1)) v precision_polynomial).1
  have k := (Major.history F a t v precision_polynomial).2
  obtain ⟨j,r⟩ := setup_degree a z
  obtain ⟨d,u⟩ := j.add ((r.add (c 1)).mul (g.add k))
  exact ⟨d,fun n t B W => u ⟨n,t,B,W⟩⟩

end SmallCover.Draft.MeshInput
