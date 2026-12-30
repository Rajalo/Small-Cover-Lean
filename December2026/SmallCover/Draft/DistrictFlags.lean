import SmallCover.Draft.DistrictSolver
import SmallCover.IncidenceVerifier

/-! A finite polygon overlay suffices for connected local search. These inputs are pointwise flags for the polygon, grid and windows, with no component labels, candidates or witness tuples. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set Exchange
structure DistrictData (t m : ℕ) where
  face : Fin t → Fin t → Bool
  material : Fin t → Bool
  tile : Fin t → Bool
  clean : Fin t → Bool
  window : Fin m → Fin t → Bool

variable {t m N q : ℕ} {P : Set XY}
namespace DistrictData
variable (A : DistrictData t m)
def alive (z : Fin m) (i : Fin t) := A.material i && A.window z i
def testCell (i : Fin t) := A.material i && A.tile i && A.clean i
def usable (z : Fin m) := (List.finRange t).any fun i => A.tile i && A.window z i
abbrev Site (t m : ℕ) := Fin m × Fin t
abbrev Mask (t : ℕ) := Fin t → Bool
def starts := Finset.univ.filter fun s : Site t m => A.usable s.1 = true ∧ A.alive s.1 s.2 = true
def bits (s : Site t m) : Mask t := CellFlags.componentClosure A.face (A.alive s.1) s.2
def masks := A.starts.image A.bits
def tuple (i : Fin t) := A.masks.filter fun b => b i = true
def tuples := (Finset.univ.filter (fun i => A.testCell i = true)).image A.tuple

/-- An arrangement of the edge supporting lines, tile sides and relevant
integer grid lines. Cells of all dimensions are included. Only the part
inside the district needs to know whether coordinates avoid grid lines. -/
structure Geometry (P : Set XY) (N q : ℕ) where
  D : CellSystem XY (Fin t)
  z : Fin m → Index 2
  found : ∀ w, (district N ∩ win q w).Nonempty → ∃ i, z i = w
  face : ∀ i j, A.face i j = true ↔ D.region i ⊆ closure (D.region j)
  poly : ∀ i, Convex ℝ (D.region i)
  mat : ∀ i x, x ∈ D.region i → (A.material i = true ↔ x ∈ interior P)
  inside : ∀ i x, x ∈ D.region i → (A.tile i = true ↔ x ∈ district N)
  good : ∀ i x, x ∈ D.region i → x ∈ district N → (A.clean i = true ↔ x ∈ off 2)
  square : ∀ r i x, x ∈ D.region i → (A.window r i = true ↔ x ∈ win q (z r))
  H : ℤ
  bounded : ∀ x ∈ interior P, ∀ i, -(H:ℝ) ≤ x i ∧ x i ≤ H

variable {A} (G : A.Geometry P N q)
def Geometry.cells (G : A.Geometry P N q) : Cells P where
  S := (Finset.univ.filter fun i => A.material i = true).image G.D.region
  cells := by
    rintro _ h
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp h
    exact ⟨G.poly i,fun x hx => (G.mat i x hx).mp (Finset.mem_filter.mp m).2⟩
  covers := by
    intro x hx
    obtain ⟨i,e⟩ := G.D.cover x
    exact ⟨_,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(G.mat i x e).mpr hx⟩,rfl⟩,e⟩
  H := G.H
  bound := G.bounded
theorem cells_size : G.cells.S.card ≤ t :=
  Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by simp))

theorem alive_iff (z : Fin m) (i) (x) (hx : x ∈ G.D.region i) :
    A.alive z i = true ↔ x ∈ interior P ∩ win q (G.z z) := by
  rw [alive,Bool.and_eq_true,G.mat i x hx,G.square z i x hx]; rfl
theorem testCell_iff (i) (x) (hx : x ∈ G.D.region i) :
    A.testCell i = true ↔ x ∈ testSet P (district N) := by
  rw [testCell,Bool.and_eq_true,Bool.and_eq_true,G.mat i x hx,G.inside i x hx]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩
    exact ⟨⟨a,b⟩,(G.good _ _ hx b).mp c⟩
  rintro ⟨⟨a,b⟩,c⟩
  exact ⟨⟨a,b⟩,(G.good _ _ hx b).mpr c⟩
theorem usable_iff (r : Fin m) : A.usable r = true ↔ (district N ∩ win q (G.z r)).Nonempty := by
  simp only [usable,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true]
  constructor
  · rintro ⟨i,a,b⟩
    have h := G.D.base_mem i
    exact ⟨_,(G.inside _ _ h).mp a,(G.square _ _ _ h).mp b⟩
  rintro ⟨x,a,b⟩
  obtain ⟨i,g⟩ := G.D.cover x
  exact ⟨i,(G.inside _ _ g).mpr a,(G.square _ _ _ g).mpr b⟩

theorem active_cells (r : Fin m) : Cellwise G.D.region (interior P ∩ win q (G.z r)) := by
  rintro i ⟨x,hx,e⟩ y hy
  exact (alive_iff G _ _ _ hy).mp ((alive_iff G _ _ _ hx).mpr e)
theorem bits_iff {s : Site t m} (hs : s ∈ A.starts) (i) (x) (hx : x ∈ G.D.region i) :
    A.bits s i = true ↔ x ∈ region P q (G.z s.1) (G.D.base s.2) :=
  CellFlags.componentClosure_correct G.D _ G.face _ (active_cells G s.1) _
    (alive_iff G s.1) (Finset.mem_filter.mp hs).2.2 hx

end DistrictData

end SmallCover.Draft.Grid
