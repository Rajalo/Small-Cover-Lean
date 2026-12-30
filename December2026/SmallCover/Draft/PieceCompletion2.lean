import SmallCover.Draft.PieceRegions

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Material
set_option maxHeartbeats 2200000
open Set Grid Scheme
variable {d q : ℕ} {X A B : Set (Pt d)} {l : ℝ}

/-- Replace the open witness by the interior of its closure.
This leaves the actual decoded set unchanged. -/
theorem connected (p : Poly A) (h : Good X l A) (cl : IsClosed X) : Piece X l A := by
  have g := good_inside h cl
  obtain ⟨u,U,o,c,_,b,rfl⟩ := h
  have e := interior_maximal (subset_closure (s:=U)) o
  exact ⟨u,interior (closure U),isOpen_interior,c.subset_closure e interior_subset,
    p.interior,interior_mono g,closure_minimal b (box_closed _ _),
    Set.Subset.antisymm (closure_mono e) (closure_minimal interior_subset isClosed_closure)⟩

/-- Each connected witness of a disconnected job can be enlarged inside
the same job to the closure of an entire component of the interior. -/
theorem enlarge (p : Poly A) (cl : IsClosed A) (g : A ⊆ X) (u : Pt d) (b : A ⊆ box u l)
    (v : Good X l B) (sub : B ⊆ A) :
    ∃ D, B ⊆ D ∧ D ⊆ A ∧ Piece X l D := by
  obtain ⟨_,U,o,c,_,_,rfl⟩ := v
  have t := interior_maximal (subset_closure.trans sub) o
  obtain ⟨x,hx⟩ := c.nonempty
  let D := connectedComponentIn (interior A) x
  have w : D ⊆ A := (connectedComponentIn_subset _ _).trans interior_subset
  have z := closure_minimal w cl
  exact ⟨closure D,closure_mono (c.isPreconnected.subset_connectedComponentIn hx t),z,
    u,D,isOpen_interior.connectedComponentIn,isConnected_connectedComponentIn_iff.mpr (t hx),
    p.interior.part x,(connectedComponentIn_subset _ _).trans (interior_mono g),z.trans b,rfl⟩

theorem disconnected {X A : Set (Pt 2)} (p : Poly A) (h : disco X l A) (cl : IsClosed X) :
    Group X l A := by
  obtain ⟨c,g⟩ := disco_ok h cl
  obtain ⟨⟨u,b⟩,I,ne,w,e⟩ := h
  have t (i : ↥I) : i.val ⊆ A := by
    rw [e]
    exact fun x m => mem_iUnion₂.mpr ⟨_,i.property,m⟩
  choose D hD s v using fun i : ↥I => enlarge p c g u b (w _ i.property) (t i)
  let L := Finset.univ.image D
  obtain ⟨i,m⟩ := ne
  refine ⟨⟨u,b⟩,L,⟨_,Finset.mem_image_of_mem D (Finset.mem_univ (⟨i,m⟩ : ↥I))⟩,?_,?_⟩
  · intro Y hY
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
    exact v j
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨j,m,a⟩ := mem_iUnion₂.mp (show x ∈ covered I from e ▸ hx)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem D (Finset.mem_univ (⟨j,m⟩ : ↥I)),
      hD ⟨j,m⟩ a⟩
  refine iUnion₂_subset fun Y hY => ?_
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hY
  exact s j

end SmallCover.Draft.Material
