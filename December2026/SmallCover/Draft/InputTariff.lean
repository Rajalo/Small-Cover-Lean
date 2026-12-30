import SmallCover.Draft.Preprocess
import SmallCover.Draft.PriceDegree

/-! Front-end budget. Charge the augmented arrangement, a ray query against every facet for each sample, all sign copies, and pairwise duplicate elimination. A lookup may inspect every retained record. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple}
def span (B : ℕ) := 616*(27*B+5)+248
def space (n B : ℕ) := 32*(span B+1)+10*n+16
def listCost (n a : ℕ) := 300000*(a+1)^2*(10*n+1)
def cap (n : ℕ) := 4*(2*(10*n)+1)^3
def reading (n : ℕ) := (cap n+1)*(10*n+1)
def preparation (M : Fin n → Triple) (B : ℕ) :=
  (arrange Finset.univ.toList (.inl 0) (rows M) (rhs M) (27*B+5)).work +
    bitCharge (space n B) (listCost n (samples M).card)
def prepareTime (n B : ℕ) :=
  arrangementTime (10*n) (27*B+5) + bitCharge (space n B) (listCost n (cap n))

theorem budget (h : inputHeight M B) :
    preparation M B ≤ prepareTime n B ∧
    ((table M).card+1)*(10*n+1) ≤ reading n ∧
    ∀ q ∈ samples M, (∀ j, RatBits (q j) (span B)) ∧
      ∀ i, ready (span B + span B + 1) (rayRows (M i) (q 0) (q 1) (q 2)) ∧
        (execute (rayRows (M i) (q 0) (q 1) (q 2))).work ≤ 265248 := by
  have l : (Finset.univ.toList : List (Tag n)).length = 10*n := by
    simp [Tag,Fintype.card_sum,Fintype.card_prod]; omega
  obtain ⟨a,z⟩ := arrangement_cost Finset.univ.toList (.inl 0) (rows M) (rhs M) (forms M)
    (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k) l.le
    (row_bits h).1 (row_bits h).2
  refine ⟨Nat.add_le_add a (bitCharge_mono le_rfl ?_),
    Nat.mul_le_mul_right _ (Nat.succ_le_succ (table_bound M)),?_⟩
  · have w : (samples M).card ≤ cap n := sample_bound M
    unfold listCost; gcongr
  intro q m
  refine ⟨z q m,fun i => ?_⟩
  have g : smallTriple (M i) (span B) :=
    fun u j => (ratBits_of_num_den _ _ (h i u j).1 (h i u j).2).mono (by unfold span; omega)
  have f := ray_certificate g (z q m 0) (z q m 1) (z q m 2)
  exact ⟨f,charge_kernel f⟩

open Scheme
variable {I : Type} {x N V : I → ℕ}

theorem setup_degree (a : Major x N) (v : Major x V) :
    Major x (fun i => prepareTime (N i) (V i)) ∧ Major x (fun i => reading (N i)) := by
  let c := Major.num x
  have r := (c 10).mul a
  have u := ((c 27).mul v).add (c 5)
  have s := ((c 616).mul u).add (c 248)
  have g := (((c 32).mul (s.add (c 1))).add r).add (c 16)
  have p := ((c 4).mul ((((c 2).mul r).add (c 1)).pow 3)).add (c 1)
  exact ⟨(r.arr u).add (g.charge (((c 300000).mul (p.pow 2)).mul (r.add (c 1)))),
    p.mul (r.add (c 1))⟩

end SmallCover.Draft.MeshInput
