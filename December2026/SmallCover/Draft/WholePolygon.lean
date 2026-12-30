import SmallCover.Draft.TileJoin
import SmallCover.Draft.DiscoOutput
import SmallCover.Draft.BuyShift

/-! Assemble physical jobs over a finite frame. Seams and the polygon frontier are recovered by density, and multiplicities are retained when the same piece is used in two tiles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
variable {M q : ℕ} {X : Set (Pt 2)} {δ : ℝ} {W : Type}
  {s : Shift M} {D : Finset Tile}

def scene (X : Set (Pt 2)) (hq : 0 < q) (s : Shift M) (t : Tile) :=
  zoom (base s t) hq '' X
def readBox (X : Set (Pt 2)) (hq : 0 < q) (s : Shift M) (j : At (Placement (M*q) q)) :=
  (zoom (base s j.1) hq).symm '' bundle (scene X hq s j.1) (M*q) q j.2
def readPart (hq : 0 < q) (s : Shift M) (L : Tile → W → Set (Pt 2)) (j : At W) :=
  (zoom (base s j.1) hq).symm '' L j.1 j.2

theorem here (hq : 0 < q) {t : Tile} {x : Pt 2} (hx : x ∈ interior X ∩ within s t) :
    zoom (base s t) hq x ∈ closure (interior (scene X hq s t) ∩ district (M*q)) := by
  rw [scene,← Homeomorph.image_interior]
  exact subset_closure ⟨mem_image_of_mem _ hx.1,(inside_iff hq).mpr hx.2⟩

theorem assemble_boxes (hq : 0 < q) (lim : 1 ≤ δ*q) (reg : closure (interior X) = X)
    (bd : ∀ t, (interior X ∩ within s t).Nonempty → t ∈ D)
    (cells : ∀ t, Cells (scene X hq s t)) (R : Tile → Finset (Placement (M*q) q))
    (ok : ∀ t ∈ D, fits (scene X hq s t) (M*q) q (R t) ∧
      ∀ V, fits (scene X hq s t) (M*q) q V → (R t).card ≤ V.card) :
    sound X (disco X (1+δ)) (printed D R) (readBox X hq s) := by
  apply assemble reg bd
  · intro t ht w hw
    have g := undo_bundle _ hq lim (cells t) w (bundle_used (ok t ht).1 (ok t ht).2 w hw)
    exact ⟨g,disco_ok g (reg ▸ isClosed_closure : IsClosed X)⟩
  intro t ht x hx
  obtain ⟨w,hw,v⟩ := mem_iUnion₂.mp (bundle_cover (ok t ht).1 (here hq hx))
  exact ⟨w,hw,_,v,Homeomorph.symm_apply_apply _ _⟩

theorem assemble_parts (hq : 0 < q) (lim : 1 ≤ δ*q) (reg : closure (interior X) = X)
    (bd : ∀ t, (interior X ∩ within s t).Nonempty → t ∈ D)
    (R : Tile → Finset W) (L : Tile → W → Set (Pt 2))
    (ok : ∀ t ∈ D, (∀ w ∈ R t, L t w ∈ pieces (scene X hq s t) q (district (M*q))) ∧
      closure (interior (scene X hq s t) ∩ district (M*q)) ⊆ ⋃ w ∈ R t, L t w) :
    sound X (Good X (1+δ)) (printed D R) (readPart hq s L) := by
  apply assemble reg bd
  · intro t ht w hw
    have g := unzoom_good _ hq lim (piece_good ((ok t ht).1 w hw))
    exact ⟨g,good_closed g,good_inside g (reg ▸ isClosed_closure : IsClosed X)⟩
  intro t ht x hx
  obtain ⟨w,hw,v⟩ := mem_iUnion₂.mp ((ok t ht).2 (here hq hx))
  exact ⟨w,hw,_,v,Homeomorph.symm_apply_apply _ _⟩

end SmallCover.Draft.Scheme
