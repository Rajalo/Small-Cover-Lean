import SmallCover.Draft.MaskCharge
import SmallCover.Draft.SearchCharge

/-! Local search with a bound using one arbitrary but fixed model-checking polynomial. The only parameter dependence outside fixed-degree arithmetic is the coefficient of that polynomial. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Logic
set_option maxHeartbeats 2200000

open Grid Grid.DistrictData Exchange Density Finset Set
variable {Polygon : Set XY → Prop} {K : RegionClass} {c γ : ℝ}
  {P : Set XY} {M q t : ℕ} {A : DistrictData t ((M*q+q)^2)}
def price (mc : ModelChecking) (d b v r : ℕ) :=
  mc.factor d b * (v+r+1)^mc.degree
def foWork (mc : ModelChecking) (d b v r : ℕ) :=
  limit v b * (price mc d b v r + overhead d b (v+r))
def connectedBudget (mc : ModelChecking) (M q b u : ℕ) :=
  databaseBound u ((M*q+q)^2) (M*q) q + foWork mc ((q+1)^2) b (u*(M*q+q)^2) u

def efficient {C : Type} (mc : ModelChecking) (N : Set (Finset C)) [Fintype C] [DecidableEq C]
    (d b v r : ℕ) (S : Finset C) (w : ℕ) :=
  ∃ (rank : rankAtMost N d) (exp : Expansion N d),
    CostTrace (mc.provide N d rank exp) d b (mc.cost N d b rank exp)
      (overhead d b (v+r)) univ S w

theorem connected_search [Fintype (District P M q)] (mc : ModelChecking)
    (pub : PlanarResults Polygon K c) (ht : AlmostEuler) (G : A.Geometry P (M*q) q)
    (hp : Polygon P) (reg : closure (interior P) = P) (pos : 0 < γ) (le : γ ≤ 1)
    {u : ℕ} (hu : t ≤ u) :
    let N := rows P (district (M*q)) q
    let b := ⌈c/γ^2⌉₊
    let v := u*(M*q+q)^2
    let d := (q+1)^2
    Function.Injective (code G) ∧
    Finset.univ.image (code G) = A.masks ∧
    (fun s => Finset.image (code G) s) '' N = (↑A.tuples : Set _) ∧
    ∃ (S : Finset (District P M q)) (w : ℕ),
      efficient mc N d b v u S w ∧
      A.databaseWork (M*q) q+w ≤ connectedBudget mc M q b u ∧
      closure (interior P ∩ district (M*q)) ⊆ ⋃ i ∈ S, i.val ∧
      ∀ U : Finset (District P M q), closure (interior P ∩ district (M*q)) ⊆ ⋃ i ∈ U, i.val →
        (S.card:ℝ) ≤ (1+γ)*U.card := by
  intro N b v d
  obtain ⟨inj,masks,rowsEq,_,rs⟩ := database_encoding G
  obtain ⟨_,sz,rank,exp,S,k,path,a,cov,ratio⟩ :=
    solver (M:=M) (q:=q) mc.provide pub ht G.cells hp reg pos le
  have vc : G.cells.S.card*(M*q+q)^2 ≤ v := Nat.mul_le_mul_right _ ((cells_size G).trans hu)
  have count : Fintype.card (District P M q) ≤ v := sz.trans vc
  have row : N.ncard ≤ u := rs.trans hu
  have upper : CallBound (mc.cost N d b rank exp) (price mc d b v u) := by
    intro X j D
    exact (mc.bound N d b rank exp X j D).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (Nat.add_le_add count row) 1) _))
  obtain ⟨w,trace,bound⟩ := search_cost path upper (overhead d b (v+u))
  refine ⟨inj,masks,rowsEq,S,w,⟨rank,exp,trace⟩,?_,cov,ratio⟩
  exact Nat.add_le_add (database_cost A hu _ _) (bound.trans
    (Nat.mul_le_mul_right _ (a.trans (limit_mono vc _))))

end SmallCover.Draft.Logic
