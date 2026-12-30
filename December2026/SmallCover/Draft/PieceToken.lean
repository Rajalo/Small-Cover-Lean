import SmallCover.Draft.ShiftConnected

/-! A stored component consists of a placement index and a sign vector. Neither the representative geometry nor its overlay vertex identifiers are needed at the destination. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData Template
variable {n N M q H d : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t u : RawTranslation}

abbrev Token (n N q : ℕ) := Fin ((N+q)^2) × Label (Lines n N q)
def unpackToken (E : Fin n → Edge) (s : Offset) (P : Set Plane)
    (N M q H : ℕ) (t : RawTranslation) (w : Token n N q) : Set XY :=
  let T := moving E s N M q H
  ⋃ i : T.Tag (rawTranslationPoint t), ⋃ _ : i.val = w.2, T.record (jobRule E P w.1) i

theorem unpack_eq (r : Fin ((N+q)^2))
    (i : (moving E s N M q H).Tag (rawTranslationPoint t)) :
    unpackToken E s P N M q H t (r,i.val) =
      (moving E s N M q H).record (jobRule E P r) i := by
  unfold unpackToken
  ext x
  constructor
  · intro m
    obtain ⟨j,g,h⟩ := mem_iUnion₂.mp m
    have e : j = i := Subtype.ext g
    subst j; exact h
  exact fun m => mem_iUnion₂.mpr ⟨i,rfl,m⟩

theorem unpack_replay
    (e : (moving E s N M q H).index t = (moving E s N M q H).index u)
    (r : Fin ((N+q)^2)) (i : (moving E s N M q H).Tag (rawTranslationPoint t))
    (a : jobRule E P r i.val) :
    unpackToken E s P N M q H u (r,i.val) = (moving E s N M q H).replay e (jobRule E P r) i := by
  let T := moving E s N M q H
  obtain ⟨x,hx⟩ := (T.same_labels e i.val).mp (realizedRegion_nonempty _ _ i)
  let j : T.Tag (rawTranslationPoint u) := ⟨i.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx⟩⟩
  have v := T.replay_at e (jobRule E P r) i hx a
  exact (unpack_eq r j).trans ((record_at T _ j hx v.1).2.trans v.2.symm)

variable {O : Overlay d} {Q : Set XY}
def candidatesFor (O : Overlay d) (N q : ℕ) (b : Mask d) :=
  let A := read O N q
  (A.starts.filter fun j => A.bits j = b).image toLex
def chooseSite (O : Overlay d) (N q : ℕ) (b : Mask d) (m : b ∈ (read O N q).masks) :
    Site d ((N+q)^2) :=
  let L := candidatesFor O N q b
  ofLex (L.min' (by
    obtain ⟨j,h,g⟩ := Finset.mem_image.mp m
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h,g⟩)⟩))
theorem chosen_site (b : Mask d) (m : b ∈ (read O N q).masks) :
    let j := chooseSite O N q b m
    j ∈ (read O N q).starts ∧ (read O N q).bits j = b := by
  unfold chooseSite
  dsimp only
  have aux (g : (candidatesFor O N q b).Nonempty) :=
    Finset.mem_image.mp (Finset.min'_mem (candidatesFor O N q b) g)
  have ne : (candidatesFor O N q b).Nonempty := by
    obtain ⟨j,h,a⟩ := Finset.mem_image.mp m
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h,a⟩)⟩
  obtain ⟨j,h,a⟩ := aux ne
  rw [← a]
  exact Finset.mem_filter.mp h

end SmallCover.Draft.Reuse
