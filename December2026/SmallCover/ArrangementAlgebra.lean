import SmallCover.Basic

/-!
# Fixed-normal determinant algebra

Only the offset column moves. Its determinant is affine in the parameters.
No assertion here identifies determinant signs with the face poset of an
arrangement or with connected components; those are separate obligations.
-/

noncomputable section
open scoped Classical

namespace SmallCover

theorem determinant_affine_offsets
    (M : Matrix (Fin 4) (Fin 4) ℚ) (j : Fin 4)
    (v u₁ u₂ u₃ : Fin 4 → ℚ) (a₁ a₂ a₃ : ℚ) :
    Matrix.det (Matrix.updateCol M j (v + a₁ • u₁ + a₂ • u₂ + a₃ • u₃)) =
      Matrix.det (Matrix.updateCol M j v) +
      a₁ * Matrix.det (Matrix.updateCol M j u₁) +
      a₂ * Matrix.det (Matrix.updateCol M j u₂) +
      a₃ * Matrix.det (Matrix.updateCol M j u₃) := by
  simp only [Matrix.det_updateCol_add, Matrix.det_updateCol_smul]

/-- Any finite cell decomposition on which traces are constant bounds the
number of distinct traces. The geometric construction of the cells is not
assumed implicitly: it is supplied as `label` and `constant`. -/
theorem trace_count_of_cell_labels {Point Candidate Cell : Type*}
    [Fintype Cell] [DecidableEq Cell] [DecidableEq Candidate]
    (hit : Candidate → Point → Prop) (S : Finset Candidate)
    (X : Finset Point) (label : Point → Cell)
    (constant : ∀ x y, label x = label y →
      S.filter (fun f => hit f x) = S.filter (fun f => hit f y)) :
    (X.image (fun x => S.filter (fun f => hit f x))).card ≤ Fintype.card Cell := by
  let g : Cell → Finset Candidate := fun z =>
    if h : ∃ x, label x = z then
      S.filter (fun f => hit f (Classical.choose h)) else ∅
  have hg (x : Point) : g (label x) = S.filter (fun f => hit f x) := by
    have hx : ∃ y, label y = label x := ⟨x, rfl⟩
    simp only [g, dif_pos hx]
    exact constant _ x (Classical.choose_spec hx)
  have hs : X.image (fun x => S.filter (fun f => hit f x)) ⊆
      Finset.univ.image g := by
    intro T hT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hT
    exact Finset.mem_image.mpr ⟨label x, Finset.mem_univ _, hg x⟩
  exact (Finset.card_le_card hs).trans (by simpa using Finset.card_image_le (s := Finset.univ) (f := g))

end SmallCover
