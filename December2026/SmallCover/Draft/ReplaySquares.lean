import SmallCover.Draft.TileRules

/-! An actual sweep answer remains optimal at every other origin in the fiber. Square edges and corners are included. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData Planar
variable {n N M q H : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane} {t u : RawTranslation}

def squareRule (c : Planar.Placement N q) (σ : Template.Label (Lines n N q)) :=
  ∀ i : Fin 2, let j := ![c.1,c.2] i
    σ (.inr (i,⟨(j.val:ℤ)-q,by have := j.isLt; simp only [cuts,Finset.mem_Icc]; omega⟩)) ≠ .negative ∧
    σ (.inr (i,⟨(j.val:ℤ)+1,by have := j.isLt; simp only [cuts,Finset.mem_Icc]; omega⟩)) ≠ .positive

theorem square_at (c : Planar.Placement N q) (p : Param) (x : Plane) :
    xy x ∈ closure ((moving E s N M q H).cut p (squareRule c)) ↔
      Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) x := by
  have eq : (moving E s N M q H).cut p (squareRule c) =
      xy '' {y | Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) y} := by
    ext y
    obtain ⟨w,rfl⟩ := xy.surjective y
    rw [xy.injective.mem_set_image]
    change squareRule c (readSigns (moving E s N M q H) p (xy w)) ↔ Sq _ _ _
    simp only [squareRule,grid_value,ne_eq,← AffineSign.holds_iff,AffineSign.holds,
      sub_neg,sub_pos,not_lt,Fin.forall_fin_two,Sq,corner,coord,show xy w 0 = w.1 from rfl,show xy w 1 = w.2 from rfl]
    simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Int.cast_add,Int.cast_sub,
      Int.cast_natCast,Int.cast_one]
    constructor
    · rintro ⟨⟨_,_⟩,_,_⟩; refine ⟨?_,?_,?_,?_⟩ <;> linarith
    · rintro ⟨_,_,_,_⟩; refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have cl : IsClosed {y | Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) y} := by
    simp only [Sq,setOf_and]
    repeat' first | apply IsClosed.inter | apply isClosed_le <;> fun_prop
  rw [eq,← xy.image_closure,cl.closure_eq,xy.injective.mem_set_image]
  rfl

theorem tile_at (P : Set Plane) (x : Plane) (N : ℕ) :
    xy x ∈ closure (interior (polyXY P) ∩ district N) ↔
      x ∈ closure (interior P ∩ openTile N) := by
  have eq : interior (polyXY P) ∩ district N = xy '' (interior P ∩ openTile N) := by
    ext y
    obtain ⟨w,rfl⟩ := xy.surjective y
    rw [polyXY,← xy.image_interior,xy.injective.mem_set_image,mem_inter_iff,xy.injective.mem_set_image]
    simp [district,openTile,Fin.forall_fin_two,xy]
  rw [eq,← xy.image_closure,xy.injective.mem_set_image]

theorem squares_exact (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (hp : 0 < H) (hq : 0 < q) (A : Selection N q) :
    let T := moving E s N M q H
    let p := rawTranslationPoint t
    Covers (fun i x => x ∈ closure (T.cut p (squareRule i))) (closure (T.cut p (demandRule E P))) A ↔
      serves (localSet (shiftAt s M t) q P) A := by
  intro T p
  change Covers _ (closure ((moving E s N M q H).cut (rawTranslationPoint t) _)) _ ↔ _
  rw [demand_exact h pr a hp hq]
  unfold Covers
  rw [xy.surjective.forall]
  simp only [tileXY,tile_at,T,square_at,serves]

theorem squares_reuse (h : Boundary E P) (pr : proper E) (a : t ∈ origins H)
    (b : u ∈ origins H) (hp : 0 < H) (hq : 0 < q) (A : Selection N q)
    (e : (moving E s N M q H).index t = (moving E s N M q H).index u) :
    serves (localSet (shiftAt s M t) q P) A ↔ serves (localSet (shiftAt s M u) q P) A :=
  (squares_exact (s:=s) (M:=M) h pr a hp hq A).symm.trans
    (((moving E s N M q H).reuse_disconnected e _ _ A).trans (squares_exact h pr b hp hq A))

end SmallCover.Draft.Reuse
