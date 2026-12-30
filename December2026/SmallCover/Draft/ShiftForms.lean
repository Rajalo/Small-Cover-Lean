import SmallCover.Draft.ConnectedProgram
import SmallCover.Draft.PolygonSigns

/-! The local grid is stationary. Substituting the inverse change of coordinates in each polygon line gives offsets affine in the two normalized integer indices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData
abbrev Lines (n N q : ℕ) := Fin n ⊕ (Fin 2 × ↥(cuts N q))
abbrev Offset := Fin 2 → ℤ
variable {n N q M H : ℕ} (E : Fin n → Edge) (s : Offset)

def gridRow (i : Fin 2) (j : Fin 2) : ℚ := if i = j then 1 else 0
def fixedTerm (e : Edge) (s : Offset) (q : ℕ) := (q:ℚ)*(bias e+nx e*s 0+ny e*s 1)
def coeff (e : Edge) (M q H : ℕ) : Fin 3 → ℚ :=
  ![(q:ℚ)*M*H*nx e,(q:ℚ)*M*H*ny e,0]
def moving (N M q H : ℕ) : Template (Lines n N q) where
  row := Sum.elim (fun i => ![nx (E i),ny (E i)]) (fun u => gridRow u.1)
  bias := Sum.elim (fun i => fixedTerm (E i) s q) (fun u => -(u.2.val:ℚ))
  slope := Sum.elim (fun i => coeff (E i) M q H) (fun _ _ => 0)

theorem lines_count (n N q : ℕ) :
    Fintype.card (Lines n N q) = n + 2*(N+2*q+1) := by
  simp [Lines,cuts_size]

def shiftAt (s : Offset) (M : ℕ) (t : RawTranslation) : Origin :=
  ![s 0+(M:ℤ)*t.2.1,s 1+(M:ℤ)*t.2.2.1]

theorem line_sign (t : RawTranslation) (a : t ∈ origins H) (hp : 0 < H)
    (hq : 0 < q) (N M : ℕ) (x : Plane) (i : Fin n) :
    let T := moving E s N M q H
    affineSign (affineValue (T.planes (.inl i)) (T.offset (rawTranslationPoint t) (.inl i))
      (xy (move (shiftAt s M t) q x))) = signs E (xy x) i := by
  obtain ⟨u,v,_,_,rfl⟩ := (origins_exact hp _).mp a
  intro T
  have hH : (H:ℝ) ≠ 0 := by positivity
  have hq' : (0:ℝ) < q := by positivity
  have g : affineValue (T.planes (.inl i)) (T.offset
      (rawTranslationPoint ((H:ℤ),u,v,0)) (.inl i))
      (xy (move (shiftAt s M ((H:ℤ),u,v,0)) q x)) =
      (q:ℝ)*affineValue (normal (E i)) (bias (E i)) (xy x) := by
    simp [affineValue,T,moving,Template.planes,Template.offset,Template.rhs,
      Fin.sum_univ_succ,normal,xy,move,shiftAt,coeff,fixedTerm,rawTranslationPoint]
    field_simp
    ring
  rw [g]
  simp [signs,affineSign,mul_neg_iff,hq',not_lt.mpr hq'.le,hq'.ne']

def readSigns {J : Type} (T : Template J) (p : Param) (x : XY) :=
  fun j => affineSign (affineValue (T.planes j) (T.offset p j) x)

theorem grid_value (p : Param) (x : XY) (r : Fin 2) (k : ↥(cuts N q)) :
    readSigns (moving E s N M q H) p x (.inr (r,k)) = affineSign (x r - k.val) := by
  fin_cases r <;>
    simp [readSigns,moving,affineValue,Template.planes,Template.offset,Template.rhs,
      gridRow,Fin.sum_univ_succ,sub_eq_add_neg]

variable {E} {P : Set Plane}
def interiorRule (E : Fin n → Edge) (P : Set Plane) (σ : Template.Label (Lines n N q)) :=
  insideRule E P (fun i => σ (.inl i))

theorem inside_local (h : Boundary E P) (pr : proper E) {t : RawTranslation} (a : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q) (N M : ℕ) (x : XY) :
    interiorRule E P (readSigns (moving E s N M q H) (rawTranslationPoint t) x) ↔
      x ∈ interior (tileXY (shiftAt s M t) q P) := by
  obtain ⟨y,rfl⟩ := xy.surjective x
  obtain ⟨z,rfl⟩ := (units (shiftAt s M t) hq).surjective y
  have e : (fun i => readSigns (moving E s N M q H) (rawTranslationPoint t)
      (xy (units (shiftAt s M t) hq z)) (.inl i)) = signs E (xy z) :=
    funext (line_sign E s t a hp hq N M z)
  rw [interiorRule,e,signs_iff h pr,polyXY,← xy.image_interior,xy.injective.mem_set_image]
  change z ∈ interior P ↔ xy (units (shiftAt s M t) hq z) ∈
    interior (xy '' (units (shiftAt s M t) hq '' P))
  rw [← xy.image_interior,xy.injective.mem_set_image,← (units _ hq).image_interior,
    (units _ hq).injective.mem_set_image]

end SmallCover.Draft.Reuse
