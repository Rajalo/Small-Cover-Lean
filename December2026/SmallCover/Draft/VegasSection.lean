import SmallCover.Draft.VegasPieces
import SmallCover.Draft.VegasDegree

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

/-! Section 2. The schedule and answer depend on the mesh and
its input bit bound alone. A benchmark enters only in the proof. -/
theorem benchmark {a : Point3} {Q : Set Point3} (v : admissible P a Q) :
    closure (interior Q) = Q ∧ IsConnected (interior Q) := by
  obtain ⟨_,_,U,c,u,rfl,_⟩ := v
  have h := interior_maximal (subset_closure (s:=U)) u
  exact ⟨Set.Subset.antisymm (closure_minimal interior_subset isClosed_closure) (closure_mono h),
    c.subset_closure h interior_subset⟩

def Correct (P : Set Point3) (n k : ℕ) (R : Whole) : Prop :=
  (∀ u ∈ R, admissible P u.1 (completePiece P u.1 u.2)) ∧
    (⋃ u ∈ R, completePiece P u.1 u.2) = P ∧
    (R.card:ℝ) ≤ 2048*(36+8*Real.log ((n:ℝ)+2))*k

def Guarantee (F : Counter) (d : ℕ) (M : Fin n → Triple) (B : ℕ)
    (P : Set Point3) (k : ℕ) : Prop :=
  (∀ S : Slots M B, done S → Correct P n k (output S)) ∧
    ∃ e : Live M B, Summable (activity e) ∧ Filter.Tendsto (activity e) Filter.atTop (𝓝 0) ∧
      bill F e ≤ ((n:ℝ)+B+k+2)^d

theorem solve (F : Counter) {d : ℕ}
    (time : ∀ n B k, allocation F n B k ≤ (n+B+k+2)^d)
    (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
    (conn : IsPreconnected (interior P)) (ht : inputHeight M B)
    {O : Whole} (h : placement P O) {k : ℕ} (m : O.card ≤ k) :
    Guarantee F d M B P k := by
  constructor
  · intro S g
    obtain ⟨ok,c⟩ := terminal T co inc ht h S g
    obtain ⟨a,u⟩ := jobs T co ok
    refine ⟨a,u,?_⟩
    have z : ((output S).card:ℝ) ≤ 8*rate n*(k:ℝ) := by
      exact_mod_cast c.trans (Nat.mul_le_mul_left _ m)
    exact z.trans (mul_le_mul_of_nonneg_right (factor n) (Nat.cast_nonneg _))
  · have e : Live M B := fun j => (available T co inc ht h ((zone_iff T co inc j).mp j.property)).2
    have p := all_trials e
    refine ⟨e,p.1,p.2.2,(ledger F T co inc conn e h).trans ?_⟩
    have l : allocation F n B O.card ≤ (n+B+k+2)^d :=
      (time _ _ _).trans (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast l

/-- Theorem 1. A single exponent works on every admissible
input and against every cover by real pieces, in particular an optimum.
The survival and cost conventions are given in VegasTime and VegasPrice. -/
theorem section_two (Bv : Barvinok) :
    ∃ d : ℕ, ∀ {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3},
      Triangulated M P → IsCompact P → FaceIncidence M → IsPreconnected (interior P) →
      inputHeight M B → ∀ {I : Type} [DecidableEq I] (O : Finset I)
      (Q : I → Set Point3) (a : I → Point3),
      (∀ i ∈ O, admissible P (a i) (Q i)) → Covers (fun i x => x ∈ Q i) P O →
      Guarantee Bv.counter d M B P O.card := by
  obtain ⟨d,time⟩ := degree Bv.counter
  refine ⟨d,?_⟩
  intro n B inst M P T co inc conn ht I dec O Q a ok cover
  obtain ⟨C,m,h,v⟩ := complete_cover_of_regular_pieces P Q a O cover
    (fun i hi => (benchmark (ok i hi)).1) (fun i hi => (benchmark (ok i hi)).2)
    (fun i hi => (ok i hi).1) (fun i hi => (ok i hi).2.1)
  exact solve _ time T co inc conn ht (O:=C) ⟨h,v⟩ m

end SmallCover.Draft.Vegas
