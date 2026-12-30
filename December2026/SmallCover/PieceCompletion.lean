import SmallCover.GridLocalization

/-! Completing admissible pieces. The exact geometric hypotheses are explicit:
a piece is the closure of its nonempty connected interior and is contained
in P and an axis-aligned unit cube. -/
noncomputable section
open scoped Classical

namespace SmallCover

/-- Enlarging a regular piece does not introduce connections through ∂P. -/
theorem regular_piece_completion (P Q : Set Point3) (a : Point3)
    (hregular : closure (interior Q) = Q) (hconn : IsConnected (interior Q))
    (hP : Q ⊆ P) (hsmall : Q ⊆ unitCube a) :
    ∃ z ∈ interior P ∩ unitCube a, Q ⊆ completePiece P a z := by
  obtain ⟨z, hz⟩ := hconn.nonempty
  have hsub : interior Q ⊆ interior P ∩ unitCube a :=
    fun _ hx => ⟨interior_mono hP hx, hsmall (interior_subset hx)⟩
  refine ⟨z, hsub hz, ?_⟩
  have hc := hconn.isPreconnected.subset_connectedComponentIn hz hsub
  intro x hx
  exact closure_mono hc (hregular.symm ▸ hx)

/-- Complete an arbitrary finite cover without increasing its cardinality. -/
theorem complete_cover_of_regular_pieces {Piece : Type*} [DecidableEq Piece]
    (P : Set Point3) (Q : Piece → Set Point3) (corner : Piece → Point3)
    (O : Finset Piece) (hcover : Covers (fun f x => x ∈ Q f) P O)
    (hregular : ∀ f ∈ O, closure (interior (Q f)) = Q f)
    (hconn : ∀ f ∈ O, IsConnected (interior (Q f)))
    (hP : ∀ f ∈ O, Q f ⊆ P) (hsmall : ∀ f ∈ O, Q f ⊆ unitCube (corner f)) :
    ∃ S : Finset (Point3 × Point3), S.card ≤ O.card ∧
      (∀ c ∈ S, c.2 ∈ interior P ∩ unitCube c.1) ∧
      Covers (fun c x => x ∈ completePiece P c.1 c.2) P S := by
  have he (i : O) := regular_piece_completion P (Q i.val) (corner i.val)
    (hregular i.val i.property) (hconn i.val i.property)
    (hP i.val i.property) (hsmall i.val i.property)
  let c : O → Point3 × Point3 := fun i => (corner i.val, Classical.choose (he i))
  have hc (i : O) : (c i).2 ∈ interior P ∩ unitCube (c i).1 ∧
      Q i.val ⊆ completePiece P (c i).1 (c i).2 := Classical.choose_spec (he i)
  refine ⟨Finset.univ.image c, ?_, ?_, ?_⟩
  · simpa using Finset.card_image_le (s := Finset.univ) (f := c)
  · intro p hp
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
    exact (hc i).1
  · intro x hx
    obtain ⟨f, hf, hxf⟩ := hcover x hx
    exact ⟨c ⟨f, hf⟩, Finset.mem_image.mpr ⟨⟨f, hf⟩, Finset.mem_univ _, rfl⟩,
      (hc ⟨f, hf⟩).2 hxf⟩

end SmallCover
