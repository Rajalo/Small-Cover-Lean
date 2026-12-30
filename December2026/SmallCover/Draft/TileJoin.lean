import SmallCover.Draft.TilePayment
import SmallCover.Draft.District

/-! The local comparison for the connected case includes repeated unit jobs and unit jobs that meet a tile solely on their boundary. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
variable {M q k : ℕ} {X : Set (Pt 2)}
theorem joined_pay (hq : 0 < q) {u : Fin k → Pt 2} (old : joined X u)
    (s : Shift M) (t : Tile) (T : Cells (zoom (base s t) hq '' X)) :
    let Y := zoom (base s t) hq '' X
    ∃ R : Finset (Local Y (district (M*q)) q),
      (closure (interior Y ∩ district (M*q)) ⊆ ⋃ i ∈ R, i.val) ∧ R.card ≤ (touch u s t).card := by
  intro Y
  let f := zoom (base s t) hq
  obtain ⟨A,g,cov⟩ := old
  let O := Finset.univ.image fun i => f '' A i
  letI : Fintype (Local Y (district (M*q)) q) := (family_finite T q _).fintype
  have h (B) (hb : B ∈ O) : Good Y q B := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hb
    exact zoom_good _ hq (g i).1
  have c : Y ⊆ covered O := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (cov hx)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),mem_image_of_mem f hi⟩
  have op : IsOpen (district (M*q)) := pane_open _
  obtain ⟨R,r,d⟩ := district_round op O h c
  exact ⟨R,(district_cover op R).mp r,d.trans (interior_pay hq (fun i => (g i).2) s t)⟩

end SmallCover.Draft.Scheme
