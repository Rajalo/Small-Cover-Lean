import SmallCover.Draft.TileAxes

/-! A real solution is charged to a tile through its containing unit squares. The disconnected comparator uses the exact same row sweep as the local result. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Planar
variable {M q k N : ℕ} {s : Shift M} {t : Tile} {X : Set (Pt 2)}

def boxes (X : Set (Pt 2)) (u : Fin k → Pt 2) := ∀ x ∈ X, ∃ i, x ∈ box (u i) 1

def joined (X : Set (Pt 2)) (u : Fin k → Pt 2) :=
  ∃ A : Fin k → Set (Pt 2), (∀ i, Good X 1 (A i) ∧ A i ⊆ box (u i) 1) ∧ X ⊆ ⋃ i, A i

def window (c : Placement N q) : Index 2 :=
  ![(c.1.val:ℤ)-q,(c.2.val:ℤ)-q]
def square (N q : ℕ) (c : Placement N q) :=
  box (fun i => (window (N:=N) (q:=q) c i:ℝ)) ((q:ℝ)+1)
def fits (X : Set (Pt 2)) (N q : ℕ) (R : Finset (Placement N q)) :=
  ∀ x ∈ closure (interior X ∩ pane N), ∃ c ∈ R, x ∈ square N q c

theorem snapped {u x : Pt 2} (hx : x ∈ pane N) (hu : x ∈ box u q) :
    ∃ c : Placement N q, box u q ⊆ square N q c := by
  obtain ⟨a,ha⟩ := one_axis (hx 0).1 (hx 0).2 (hu 0).1 (hu 0).2
  obtain ⟨b,hb⟩ := one_axis (hx 1).1 (hx 1).2 (hu 1).1 (hu 1).2
  refine ⟨(a,b),?_⟩
  intro y hy i
  fin_cases i
  · simpa [window,coord] using ha _ (hy 0).1 (hy 0).2
  simpa [window,coord] using hb _ (hy 1).1 (hy 1).2

theorem boxes_pay (hq : 0 < q) {u : Fin k → Pt 2} (old : boxes X u)
    (s : Shift M) (t : Tile) :
    ∃ S, fits (zoom (base s t) hq '' X) (M*q) q S ∧ S.card ≤ (touch u s t).card := by
  let f := zoom (base s t) hq
  let D := interior (f '' X) ∩ pane (M*q)
  let A := (touch u s t).filter fun j => (box (f (u j)) q ∩ pane (M*q)).Nonempty
  have snap (i : ↥A) : ∃ c : Placement (M*q) q, box (f (u i.val)) q ⊆ square (M*q) q c := by
    obtain ⟨_,g,h⟩ := (Finset.mem_filter.mp i.property).2
    exact snapped h g
  choose r hr using snap
  let S := A.attach.image r
  refine ⟨S,?_,Finset.card_image_le.trans ?_⟩
  · have cl : IsClosed (⋃ c ∈ S, square (M*q) q c) :=
      isClosed_biUnion_finset fun _ _ => box_closed _ _
    have sub : D ⊆ ⋃ c ∈ S, square (M*q) q c := by
      rintro y ⟨h,g⟩
      obtain ⟨x,hx,rfl⟩ := interior_subset h
      obtain ⟨i,m⟩ := old x hx
      have p : i ∈ touch u s t := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,pay ((inside_iff hq).mp g) m⟩
      have z : f x ∈ box (f (u i)) q := zoom_box hq m
      have w : i ∈ A := Finset.mem_filter.mpr ⟨p,_,z,g⟩
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem r (Finset.mem_attach A ⟨i,w⟩),hr ⟨i,w⟩ z⟩
    intro x h
    obtain ⟨i,m,p⟩ := mem_iUnion₂.mp (closure_minimal sub cl h)
    exact ⟨i,m,p⟩
  rw [Finset.card_attach]
  exact Finset.card_filter_le _ _

theorem interior_pay (hq : 0 < q) {u : Fin k → Pt 2} {A : Fin k → Set (Pt 2)}
    (fit : ∀ i, A i ⊆ box (u i) 1) (s : Shift M) (t : Tile) :
    let f := zoom (base s t) hq
    let R := Finset.univ.image (fun i => f '' A i)
    (R.filter fun B => (interior B ∩ pane (M*q)).Nonempty).card ≤ (touch u s t).card := by
  intro f R
  apply le_trans _ (Finset.card_image_le (s:=touch u s t) (f:=fun i => f '' A i))
  apply Finset.card_le_card
  intro b h
  obtain ⟨m,y,hy,hd⟩ := Finset.mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨x,hx,rfl⟩ := interior_subset hy
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,pay ((inside_iff hq).mp hd) (fit i hx)⟩,rfl⟩

end SmallCover.Draft.Scheme
