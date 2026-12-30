import SmallCover.Draft.SpatialSamples
import SmallCover.Draft.HistoryRuntime
import SmallCover.Draft.HistoryTickets

/-! A closed sign table for the original mesh. Discarding the extra projected planes leaves exactly the signs used by history sampling and decoding. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.MeshInput
set_option maxHeartbeats 2200000

open Grid Ray Events Set Lattice
open History
variable {n B : ℕ} [NeZero n] {M : Fin n → Triple} {P : Set Point3}

def kept (M : Fin n → Triple) := (samples M).filter (fun q => keep M q = true)
def table (M : Fin n → Triple) := (kept M).image (sign M)
def inside (M : Fin n → Triple) (σ : Fin n → AffineSign) :=
  decide (∃ τ ∈ table M, rationalFaceFlag σ τ = true)

theorem union_eq (T : Triangulated M P) (par : VerticalParity M P) :
    (⋃ q ∈ kept M, closure (chamber M q)) = P := by
  apply Subset.antisymm
  · refine iUnion₂_subset fun q hq => closure_minimal
      (chamber_in T par (Finset.mem_filter.mp hq).2) ?_
    exact T.regular ▸ isClosed_closure
  let K := ⋃ q ∈ kept M, closure (chamber M q)
  have closed : IsClosed K := isClosed_biUnion_finset fun _ _ => isClosed_closure
  have sub : interior P ⊆ K := by
    intro x hx
    by_contra neg
    obtain ⟨y,⟨hy,no⟩,h⟩ := misses_all (forms M) (biases M) (live T) Finset.univ
      (isOpen_interior.inter closed.isOpen_compl) ⟨x,hx,neg⟩
    obtain ⟨q,hq,g,a⟩ := kept_at T par hy (fun i => h i (Finset.mem_univ _))
    exact no (mem_iUnion₂.mpr ⟨q,Finset.mem_filter.mpr ⟨hq,g⟩,subset_closure a⟩)
  exact T.regular.symm.subset.trans (closure_minimal sub closed)

theorem table_exact (T : Triangulated M P) (co : IsCompact P) (inc : FaceIncidence M) :
    Solid (f M) (ratB M) (inside M) = P := by
  have eq := union_eq T (vertical_parity T co inc)
  ext x
  obtain ⟨σ,hx⟩ := affineCell_cover (f M) (b M) x
  rw [Solid,signRegion_mem_of_cell _ _ _ _ hx,inside,decide_eq_true_eq,← eq]
  constructor
  · rintro ⟨τ,e,g⟩
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp e
    have y := restrictSigns (located M q)
    exact mem_iUnion₂.mpr ⟨q,hq,(affineCell_subset_closure_iff_signFace (f M) (b M)
      (sign M q) σ ⟨_,y⟩ ⟨x,hx⟩).mpr (by simpa [SignFace,rationalFaceFlag] using g) hx⟩
  intro m
  obtain ⟨q,hq,g⟩ := mem_iUnion₂.mp m
  have l := (affineCell_subset_closure_iff_signFace (f M) (b M)
    (sign M q) σ ⟨_,restrictSigns (located M q)⟩ ⟨x,hx⟩).mp
    (affineCell_closure_cellwise _ _ _ _ ⟨x,hx,g⟩)
  exact ⟨_,Finset.mem_image_of_mem _ hq,by simpa [SignFace,rationalFaceFlag] using l⟩

theorem sample_bound (M : Fin n → Triple) :
    (samples M).card ≤ 4*(2*(10*n)+1)^3 := by
  have a := listedArrangementPoints_card Finset.univ.toList (.inl 0) (rows M) (rhs M) (forms M)
    (fun j k => congrFun (congrFun (rationalSpatialForms_matrix _) j) k)
  have l : (Finset.univ.toList : List (Tag n)).length = 10*n := by
    simp [Tag,Fintype.card_sum,Fintype.card_prod]; omega
  rw [l] at a
  exact a

theorem table_bound (M : Fin n → Triple) : (table M).card ≤ 4*(2*(10*n)+1)^3 :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (sample_bound M))

end SmallCover.Draft.MeshInput
