import SmallCover.Draft.Instance

/-! Closed tiles with integral corners. This is the mandatory part of
the material. It need not be connected. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Gadgets
variable {m k K : ℕ} {G : ℤ → ℤ → Prop} {X : Set Addr}

abbrev Rect := Addr × Addr

def box (e : Rect) : Set Plane :=
  Set.Icc (e.1.1:ℝ) (e.2.1:ℝ) ×ˢ Set.Icc (e.1.2:ℝ) (e.2.2:ℝ)
def material (S : Set Rect) := ⋃ e ∈ S, box e
def tile (z : Addr) : Rect := (z, (z.1+1,z.2+1))
def tiles (X : Set Addr) := material (tile '' X)

theorem mem_tiles {p : Plane} :
    p ∈ tiles X ↔ ∃ z ∈ X, Sq 1 (realPt z) p := by
  have h (z : Addr) : p ∈ box (tile z) ↔ Sq 1 (realPt z) p := by
    simp only [box,tile,Sq,realPt,Set.mem_prod, Set.mem_Icc, Int.cast_add, Int.cast_one,and_assoc]
  simp only [tiles,material,Set.biUnion_image,Set.mem_iUnion,exists_prop,h]

theorem whole_tile {d : ℤ} {a z : Addr} {p : Plane} (h : hit d a z)
    (g : Sq 1 (realPt z) p) : Sq (len d) (realPt a) p := by
  obtain ⟨⟨l,r⟩,b,t⟩ := h
  have L : (a.1:ℝ) ≤ z.1 := by exact_mod_cast l
  have R : (z.1:ℝ)+1 ≤ (a.1:ℝ)+len d := by exact_mod_cast (show z.1+1 ≤ a.1+len d by omega)
  have B : (a.2:ℝ) ≤ z.2 := by exact_mod_cast b
  have T : (z.2:ℝ)+1 ≤ (a.2:ℝ)+len d := by exact_mod_cast (show z.2+1 ≤ a.2+len d by omega)
  exact ⟨L.trans g.1,g.2.1.trans R,B.trans g.2.2.1,g.2.2.2.trans T⟩

theorem fill_tiles {d : ℤ} (hc : PointCover d K X) : HasBoxes (len d) (tiles X) K := by
  obtain ⟨u,h⟩ := hc
  refine ⟨fun i => realPt (⌈(u i).1⌉,⌈(u i).2⌉),?_⟩
  intro p hp
  obtain ⟨z,hz,g⟩ := mem_tiles.mp hp
  obtain ⟨i,hi⟩ := h z hz
  exact ⟨i,whole_tile (snapped hi) g⟩

theorem tile_layout (hm : 4 ≤ m) (ir : ∀ a, ¬G a a) :
    Layout G m k (blocks k).card (len m) (points G m k) (tiles (points G m k)) := by
  constructor
  · exact fun u h => (decode hm le_rfl ⟨u,h⟩).2
  · exact fun h => fill_tiles ((point_equivalence hm ir).mpr ((pair_test G ir m k).mp h))
  · intro z hz a b ha ha' hb hb'
    apply mem_tiles.mpr
    refine ⟨z,hz,?_⟩
    simp only [Sq,realPt]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The scaled, thickened mandatory tiles suffice for the unrestricted
square budget equivalence. This theorem makes no polygon assumption. -/
theorem thick_tiles (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    HasBoxes (side (len m) (blocks k).card)
      (scaled (blocks k).card (tiles (points G m k))) (blocks k).card ↔ Clique G m k :=
  transfer ir (budget_pos hk) (tile_layout hm ir)

/-- Extra material can never create a false positive. -/
theorem extension_sound (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    {F : Set Plane} (hF : tiles (points G m k) ⊆ F)
    (c : HasBoxes (side (len m) (blocks k).card) (scaled (blocks k).card F) (blocks k).card) :
    Clique G m k := by
  apply (thick_tiles hm hk ir).mp
  obtain ⟨u,hu⟩ := c
  refine ⟨u,?_⟩
  rintro _ ⟨v,⟨z,hz,a,b⟩,rfl⟩
  exact hu _ ⟨v,⟨z,hF hz,a,b⟩,rfl⟩
end SmallCover.Draft.Mesh
