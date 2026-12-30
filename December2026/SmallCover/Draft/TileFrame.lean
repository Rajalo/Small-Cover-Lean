import SmallCover.Draft.WholePolygon
import SmallCover.Draft.OriginFrame

/-! The parameter code has two locked coordinates. Recovering the other coordinates gives a bijection onto the physical tile frame, with the actual scale used by the benchmark proof. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Planar Reuse Lattice
variable {n B M q H : ℕ} {E : Fin n → Edge} {P : Set Plane}
def offset (s : Shift M) : Offset := ![s.1.val,s.2.val]
theorem shift_ok (s : Shift M) : isShift (offset s) M := by
  intro i
  fin_cases i
  · exact ⟨by simp [offset],by simp [offset]⟩
  exact ⟨by simp [offset],by simp [offset]⟩

def encode (H : ℕ) (t : Tile) : RawTranslation := ((H:ℤ),t.1,t.2,0)
def decode (a : RawTranslation) : Tile := (a.2.1,a.2.2.1)
def frameTiles (H : ℕ) := (origins H).image decode

theorem encode_decode (v : 0 < H) {a} (h : a ∈ origins H) : encode H (decode a) = a := by
  obtain ⟨x,y,_,_,rfl⟩ := (origins_exact v _).mp h
  rfl
theorem frame_mem (v : 0 < H) {t} : t ∈ frameTiles H ↔ encode H t ∈ origins H := by
  constructor
  · intro e
    obtain ⟨a,m,rfl⟩ := Finset.mem_image.mp e
    rwa [encode_decode v m]
  exact fun e => Finset.mem_image.mpr ⟨_,e,rfl⟩

theorem frame_sum (v : 0 < H) (f : RawTranslation → ℕ) :
    (∑ a ∈ origins H, f a) = ∑ t ∈ frameTiles H, f (encode H t) := by
  unfold frameTiles
  rw [Finset.sum_image]
  · exact Finset.sum_congr rfl fun i hi => congrArg f (encode_decode v hi).symm
  exact fun _ hi _ hj e => (encode_decode v hi).symm.trans
    ((congrArg (encode H) e).trans (encode_decode v hj))

def origin (H : ℕ) (s : Shift M) (t : Tile) := shiftAt (offset s) M (encode H t)

theorem scene_eq (P : Set Plane) (hq : 0 < q) (H : ℕ) (s : Shift M) (t : Tile) :
    scene (polyXY P) hq s t = tileXY (origin H s t) q P := by
  unfold scene tileXY polyXY localSet
  rw [image_image,image_image]
  apply congrArg (fun f : Plane → XY => f '' P)
  funext p i
  fin_cases i <;> simp [xy,zoom,base,Shifts.line,origin,shiftAt,move,encode,offset,mul_comm]

theorem full_frame (h : Boundary E P) (co : IsCompact P) (he : EdgeHeight E B)
    (hq : 0 < q) (s : Shift M) (t : Tile) (g : (interior (polyXY P) ∩ within s t).Nonempty) :
    t ∈ frameTiles (frame B M) := by
  obtain ⟨x,hx⟩ := g
  rw [frame_mem (frame_positive B M)]
  apply all_origins h co he (shift_ok s) hq ![t.1,t.2]
  have a : zoom (base s t) hq x ∈ interior (scene (polyXY P) hq s t) := by
    rw [scene,← Homeomorph.image_interior]
    exact mem_image_of_mem _ hx.1
  rw [scene_eq P hq (frame B M)] at a
  exact ⟨_,a,(inside_iff hq).mpr hx.2⟩

theorem scale_proper (pr : proper E) (a : Origin) (hq : 0 < q) :
    proper (localList a q E) := by
  intro i b
  apply pr i
  funext k
  exact sub_left_inj.mp (mul_left_cancel₀ (show (q:ℚ) ≠ 0 by positivity)
    (show (q:ℚ)*(E i 0 k-a k)=q*(E i 1 k-a k) from congrFun b k))

theorem cells_of_polygon (h : Boundary E P) (pr : proper E) (co : IsCompact P)
    (he : EdgeHeight E B) : Nonempty (Cells (polyXY P)) := by
  let C := affineCell (normal ∘ E) (fun i => (bias (E i):ℝ))
  let S := (Finset.univ.filter (insideRule E P)).image C
  refine ⟨⟨S,?_,?_,(2:ℤ)^B,?_⟩⟩
  · intro U hu
    obtain ⟨r,m,rfl⟩ := Finset.mem_image.mp hu
    refine ⟨affineCell_convex _ _ _,?_⟩
    intro x hx
    have eq : signs E x = r := funext fun i => (AffineSign.holds_iff _ _).mp (hx i)
    rw [← signs_iff h pr,eq]
    exact (Finset.mem_filter.mp m).2
  · intro x hx
    have e := (signs_iff h pr x).mpr hx
    exact ⟨_,Finset.mem_image_of_mem C (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e⟩),
      fun i => affineSign_holds _⟩
  intro x hx i
  obtain ⟨p,g,rfl⟩ := interior_subset hx
  simpa using abs_le.mp (polygon_bound h co he i p g)

theorem scene_cells (h : Boundary E P) (pr : proper E) (co : IsCompact P)
    (he : EdgeHeight E B) (hq : 0 < q) (s : Shift M) (t : Tile) :
    Nonempty (Cells (scene (polyXY P) hq s t)) := by
  rw [scene_eq P hq 1]
  let a := origin 1 s t
  let W := B+(a 0).natAbs+(a 1).natAbs
  have hh : EdgeHeight E W := fun i v j => (he i v j).mono (by unfold W; omega)
  have hb : originBits a W := by
    intro i
    have l : W ≤ 2^W := (Nat.lt_two_pow_self (n:=W)).le
    have e : (W:ℤ) ≤ 2^W := by exact_mod_cast l
    apply le_trans _ e
    rw [← Int.natCast_natAbs]
    apply Int.ofNat_le.mpr
    fin_cases i
    · change (a 0).natAbs ≤ W; unfold W; omega
    change (a 1).natAbs ≤ W; unfold W; omega
  exact cells_of_polygon (scale_boundary h a hq) (scale_proper pr a hq)
    (co.image (units a hq).continuous) (scale_height hh hb q)

end SmallCover.Draft.Scheme
