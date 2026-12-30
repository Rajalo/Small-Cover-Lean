import SmallCover.Draft.VegasCells

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Vegas
set_option maxHeartbeats 2200000

open Set FiniteProbability Trials
open scoped Topology BigOperators
set_option maxRecDepth 2600

open Grid Ray Events MeshInput Lattice
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3} {z : Grid3}

abbrev Whole := Finset (Point3 × Point3)

def placement (P : Set Point3) (O : Whole) :=
  (∀ c ∈ O, c.2 ∈ interior P ∩ unitCube c.1) ∧
    Covers (fun c x => x ∈ completePiece P c.1 c.2) P O

def quota (n : ℕ) (O : Whole) (z : Grid3) :=
  min (localBudget n) (O.filter (fun c => z ∈ cells8 c.1)).card

variable (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M)
variable (ht : inputHeight M B) {O : Whole} (hc : placement P O)

include T co inc ht hc in
theorem budgeted (z : Grid3) :
    ∃ S : Finset (label M B z), S.card ≤ quota n O z ∧ Covers (hits M B z) (demand M z) S := by
  have start := grid_encoded_budget (planeRows M) (planeBias M) (f M)
    (integerSpatialForms_matrix _) P T.cellwise (27*B+5)
    (fun i j => by exact_mod_cast (plane_height ht i).1 j) Prod.fst Prod.snd O hc.1 hc.2 z
  rw [Fintype.card_fin] at start
  obtain ⟨V,hv,cv⟩ := start
  change ∃ S : Finset (EncodedCandidate (f M) (fun i => (displacement M z i:ℝ)) (body M z)
    (candidateDenominator n (27*B+5))), S.card ≤ quota n O z ∧
    Covers (fun c x => x ∈ encodedPiece c) (gridDemand (body M z) 0) S
  rw [displaced,translate T co inc]
  refine ⟨V,hv,?_⟩
  intro x hx
  have g : x + gridCorner z ∈ gridDemand P z := by
    apply (gridDemand_sub_iff P z _).mp
    simpa [gridDemand,gridCorner] using hx
  obtain ⟨c,m,h⟩ := cv _ g
  exact ⟨c,m,by simpa using (gridCandidate_sub_iff c _).mpr h⟩

include T co inc in
theorem actual (h : z ∈ occupiedGrid P) : (demand M z).Nonempty := by
  obtain ⟨x,h⟩ := h
  exact ⟨_,(shift_demand T co inc z x).mpr (subset_closure h)⟩

include T co inc ht hc in
theorem available (h : z ∈ occupiedGrid P) : 0 < quota n O z ∧ Nonempty (label M B z) := by
  obtain ⟨S,a,c⟩ := budgeted T co inc ht hc z
  obtain ⟨x,hx⟩ := actual T co inc h
  obtain ⟨i,m,_⟩ := c x hx
  exact ⟨(Finset.card_pos.mpr ⟨i,m⟩).trans_le a,⟨i⟩⟩

def anchor (u : label M B z) : Point3 × Point3 :=
  (encodedCorner u + gridCorner z, encodedBase u + gridCorner z)

include T co inc in
theorem global_valid (u : label M B z) : (anchor u).2 ∈ interior P ∩ unitCube (anchor u).1 := by
  have h : encodedBase u ∈ interior (body M z) ∩ unitCube (encodedCorner u) := encodedBase_valid u
  rw [translate T co inc,local_ambient_preimage] at h
  exact h

include T co inc in
theorem move_back {S : Finset (label M B z)} (h : Covers (hits M B z) (demand M z) S) :
    Covers (fun c x => x ∈ completePiece P c.1 c.2) (gridDemand P z) (S.image anchor) := by
  intro x hx
  obtain ⟨u,m,g⟩ := h _ ((shift_demand T co inc z x).mpr hx)
  refine ⟨anchor u,Finset.mem_image.mpr ⟨u,m,rfl⟩,?_⟩
  have a : encodedBase u ∈ interior (body M z) ∩ unitCube (encodedCorner u) := encodedBase_valid u
  change x - gridCorner z ∈ completePiece (body M z) (encodedCorner u) (encodedBase u) at g
  rw [translate T co inc] at a g
  simpa [anchor] using (completePiece_add_iff P _ _ _ _ a).mp g

end SmallCover.Draft.Vegas

