import SmallCover.Draft.VegasZones

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 320000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

abbrev Slots (M : Fin n → Triple) (B : ℕ) :=
  ∀ z : ↥(zones M), ∀ i : Guess n, Stage (hits M B z) (demand M z) i

def done (S : Slots M B) := ∀ z, finished (S z)
def output (S : Slots M B) : Whole :=
  unionCover (fun z => (select (S z)).image anchor)

variable (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
variable (ht : inputHeight M B) {O : Whole} (hc : placement P O)

include T co inc ht hc in
theorem cell (S : Slots M B) (d : done S) (z : zones M) :
    Covers (fun c x => x ∈ completePiece P c.1 c.2) (gridDemand P z) ((select (S z)).image anchor) ∧
    ((select (S z)).image anchor).card ≤ rate n*quota n O z := by
  obtain ⟨p,ne⟩ := available T co inc ht hc ((zone_iff T co inc z).mp z.property)
  letI := ne
  obtain ⟨V,b,q⟩ := budgeted T co inc ht hc z
  have g := selected (S z) (d z) p (Nat.min_le_left _ _) V q b
  exact ⟨move_back T co inc g.1,Finset.card_image_le.trans g.2⟩

include T co inc hc in
theorem zone_count : (zones M).card ≤ 8*O.card := by
  let pieces (u : Point3 × Point3) := completePiece P u.1 u.2
  have small : ∀ u ∈ O, pieces u ⊆ unitCube u.1 :=
    fun u _ => completePiece_subset_cube P u.1 u.2
  obtain ⟨R,h,c⟩ := occupied8 P pieces Prod.fst O small hc.2
  rwa [show zones M = R from Finset.ext fun z => (zone_iff T co inc z).trans (h z).symm]

include T co inc ht hc in
theorem terminal (S : Slots M B) (d : done S) :
    placement P (output S) ∧ (output S).card ≤ 8*rate n*O.card := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c m
    obtain ⟨z,_,h⟩ := Finset.mem_biUnion.mp m
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp h
    exact global_valid T co inc u
  · intro x hx
    have fz : (occupiedGrid P).Finite := by
      rw [show occupiedGrid P = ↑(zones M) from Set.ext fun z => (zone_iff T co inc z).symm]
      exact Finset.finite_toSet _
    rw [gridDemand_cover P T.regular fz] at hx
    obtain ⟨z,h⟩ := Set.mem_iUnion.mp hx
    obtain ⟨m,g⟩ := Set.mem_iUnion.mp h
    obtain ⟨u,w,r⟩ := (cell T co inc ht hc S d ⟨z,(zone_iff T co inc z).mpr (fz.mem_toFinset.mp m)⟩).1 x g
    exact ⟨u,Finset.mem_biUnion.mpr ⟨_,Finset.mem_univ _,w⟩,r⟩
  · have q : (∑ z : ↥(zones M), quota n O z) ≤ 8*O.card := by
      apply le_trans _ (charge8 (zones M) O Prod.fst)
      rw [← Finset.sum_attach (zones M),Finset.attach_eq_univ]
      exact Finset.sum_le_sum fun _ _ => Nat.min_le_right _ _
    refine (unionCover_card_le _).trans ((Finset.sum_le_sum
      (fun z _ => (cell T co inc ht hc S d z).2)).trans ?_)
    rw [← Finset.mul_sum]
    exact (Nat.mul_le_mul_left _ q).trans_eq (by ring)

end SmallCover.Draft.Vegas


