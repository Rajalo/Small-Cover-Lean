import SmallCover.Draft.PanelIdentifiers

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace Walk
variable {J : Type} (l : List J) (a : J) (A : Matrix J (Fin 3) ℚ) (b : J → ℚ)

def anySample (f : Sample → Bool) :=
  feed (Lattice.test l a A b) l.length
    (fun p σ => p || f (witness l a A b σ)) false

theorem found (f : Sample → Bool) : anySample l a A b f = true ↔
    ∃ q ∈ listedArrangementPoints l a A b, f q = true := by
  have aux (u : List Sample) (r : Bool) :
      u.foldl (fun p q => p || f q) r = true ↔ r = true ∨ ∃ q ∈ u, f q = true := by
    induction u generalizing r with
    | nil => simp
    | cons q u ih =>
      rw [List.foldl_cons,ih,Bool.or_eq_true,or_assoc]
      simp
  rw [anySample,scan]
  change ((order _ _).foldl (fun p σ => p || f (witness l a A b σ)) false = true) ↔ _
  have g := List.foldl_map (l:=order (Lattice.test l a A b) l.length) (init:=false)
    (f:=witness l a A b) (g:=fun p q => p || f q)
  rw [← g,aux,← range_eq]
  simp [items]

open MeshInput
variable {n : ℕ} [NeZero n]

def material (M : Fin n → Triple) (σ : Fin n → AffineSign) :=
  anySample Finset.univ.toList (.inl 0) (rows M) (MeshInput.rhs M)
    (fun q => keep M q && rationalFaceFlag σ (sign M q))

theorem material_eq (M : Fin n → Triple) :
    material M = MeshInput.inside M := by
  funext σ
  apply Bool.eq_iff_iff.mpr
  rw [material,found,MeshInput.inside,decide_eq_true_eq]
  constructor
  · rintro ⟨q,m,e⟩
    obtain ⟨k,g⟩ := Bool.and_eq_true _ _ |>.mp e
    exact ⟨_,Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨m,k⟩,rfl⟩,g⟩
  rintro ⟨τ,m,w⟩
  obtain ⟨q,u,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨s,k⟩ := Finset.mem_filter.mp u
  exact ⟨q,s,by rw [k,w,Bool.and_true]⟩

end Walk

namespace View
variable {J : Type} [Fintype J] (V : View J)

def implicitOpen : View J where
  toTable := V.tab
  ok σ := decide (∃ i : V.Slot, V.tab.signs (V.read i) = σ ∧
    ∀ j : V.Slot, V.tab.leFace (V.read i) (V.read j) = true → V.active (V.read j) = true)

theorem open_eq : V.implicitOpen = V.opened := by
  unfold implicitOpen opened
  apply congrArg (View.mk V.tab)
  funext σ
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,CellFlags.interior,CellFlags.closure,Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨i,e,f⟩
    refine ⟨V.read i,e,?_⟩
    rintro ⟨v,k,r⟩
    obtain ⟨j,rfl⟩ := V.tab.at_bijective.2 v
    rw [f j r] at k; contradiction
  rintro ⟨v,e,f⟩
  obtain ⟨i,rfl⟩ := V.tab.at_bijective.2 v
  refine ⟨i,e,fun j r => ?_⟩
  by_contra h
  exact f ⟨V.read j,by simpa using h,r⟩

variable {n : ℕ} [NeZero n]
def compactView (M : Fin n → Triple) (b : ℕ) : View (Fin n) :=
  ({mesh M b with ok := Walk.material M} : View (Fin n)).implicitOpen

theorem compact_eq (M : Fin n → Triple) (b : ℕ) :
    compactView M b = (mesh M b).opened := by
  rw [compactView,open_eq,Walk.material_eq]
  rfl

end View
end SmallCover.Draft.Panels
