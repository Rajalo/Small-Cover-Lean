import SmallCover.PolyhedralTraces

/-! Finite local component covers obtained from the actual spatial cells.
The base points here are arbitrary real points; no rational candidate reduction
or algorithmic construction is asserted. -/
noncomputable section
open scoped Classical

namespace SmallCover

/-- One representative per active cell suffices to cover the closure of A by
component closures. All selected representatives actually belong to A. -/
theorem finite_component_closure_cover {X Cell : Type*}
    [TopologicalSpace X] [Fintype Cell] [DecidableEq Cell]
    (region : Cell → Set X) (hconn : ∀ i, IsPreconnected (region i))
    (hcover : ∀ x, ∃ i, x ∈ region i) (A : Set X) (hA : Cellwise region A) :
    ∃ B : Finset X, B.card ≤ Fintype.card Cell ∧
      (∀ a ∈ B, a ∈ A) ∧
      ∀ x ∈ closure A, ∃ a ∈ B, x ∈ closure (connectedComponentIn A a) := by
  let active : Finset Cell := Finset.univ.filter (fun i => (region i ∩ A).Nonempty)
  have hn (i : active) : (region i.val ∩ A).Nonempty := (Finset.mem_filter.mp i.property).2
  let base : active → X := fun i => Classical.choose (hn i)
  have hb (i : active) : base i ∈ region i.val ∧ base i ∈ A := Classical.choose_spec (hn i)
  have hcov : Covers (fun i x => x ∈ closure (connectedComponentIn A (base i))) A Finset.univ := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    have ha : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x, hi, hx⟩
    let j : active := ⟨i, ha⟩
    refine ⟨j, Finset.mem_univ _, subset_closure ?_⟩
    exact ((hconn i).subset_connectedComponentIn (hb j).1 (hA i ⟨x, hi, hx⟩)) hi
  have hcl : Covers (fun i x => x ∈ closure (connectedComponentIn A (base i)))
      (closure A) Finset.univ := by
    by_contra h
    obtain ⟨x, hx, hmiss⟩ := finite_closed_cover_witness
      (fun i => closure (connectedComponentIn A (base i))) (fun _ => isClosed_closure)
      A Finset.univ h
    exact hmiss (hcov x hx)
  refine ⟨Finset.univ.image base, ?_, ?_, ?_⟩
  · calc
      _ ≤ Fintype.card active := by simpa using Finset.card_image_le (f := base) (s := Finset.univ)
      _ = active.card := Fintype.card_coe _
      _ ≤ Fintype.card Cell := by
        simpa using Finset.card_le_card (Finset.filter_subset (s := Finset.univ) _)
  · intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hb i).2
  · intro x hx
    obtain ⟨i, hi, hix⟩ := hcl x hx
    exact ⟨base i, Finset.mem_image.mpr ⟨i, hi, rfl⟩, hix⟩

/-- An unrestricted local cover has a cubic number of complete pieces. This
uses the original P for connectivity, and does not clip P before taking it. -/
theorem local_completePiece_cover {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (a : Point3) :
    ∃ B : Finset Point3, B.card ≤ 32 * (Fintype.card J + 7) ^ 3 ∧
      (∀ z ∈ B, z ∈ interior P ∩ unitCube a) ∧
      Covers (fun z x => x ∈ completePiece P a z)
        (closure (interior P ∩ unitCube a)) B := by
  let F : J ⊕ (Fin 3 × Bool) → Point3 →L[ℝ] ℝ := Sum.elim f cubeLinear
  let D : J ⊕ (Fin 3 × Bool) → ℝ := Sum.elim b (cubeBias a)
  have hPref : Cellwise (affineCell F D) P := hP.refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inl j), fun x hx j => hx (Sum.inl j)⟩)
  have hint : Cellwise (affineCell F D) (interior P) :=
    cellwise_interior _ (affineCell_cover F D) (affineCell_closure_cellwise F D) P hPref
  have hcube : Cellwise (affineCell F D) (unitCube a) := (unitCube_cellwise a).refine (by
    intro σ
    exact ⟨fun j => σ (Sum.inr j), fun x hx j => hx (Sum.inr j)⟩)
  have hA := hint.inter hcube
  obtain ⟨B, hB, hb, hcov⟩ := finite_component_closure_cover (realizedRegion F D)
    (realizedRegion_preconnected F D) (realizedRegion_cover F D)
    (interior P ∩ unitCube a) (fun σ hσ => hA σ.val hσ)
  refine ⟨B, hB.trans ?_, hb, hcov⟩
  have h := realizedAffineCell_card_le F D 3 (by norm_num [Point3, Module.finrank_prod])
  apply h.trans
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have hbase : 2 * (Fintype.card J + 3 * 2) + 1 ≤ 2 * (Fintype.card J + 7) := by omega
  calc
    (3 + 1) * (2 * (Fintype.card J + 3 * 2) + 1) ^ 3
        ≤ 4 * (2 * (Fintype.card J + 7)) ^ 3 := by gcongr
    _ = _ := by ring

/-- In particular the intended local demand, using the interior of the grid
cube, is covered by the same complete pieces. -/
theorem local_demand_completePiece_cover {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P) (a : Point3) :
    ∃ B : Finset Point3, B.card ≤ 32 * (Fintype.card J + 7) ^ 3 ∧
      (∀ z ∈ B, z ∈ interior P ∩ unitCube a) ∧
      Covers (fun z x => x ∈ completePiece P a z)
        (closure (interior P ∩ interior (unitCube a))) B := by
  obtain ⟨B, hB, hb, hcov⟩ := local_completePiece_cover f b P hP a
  refine ⟨B, hB, hb, fun x hx => hcov x ?_⟩
  exact closure_mono (Set.inter_subset_inter_right _ interior_subset) hx

end SmallCover
