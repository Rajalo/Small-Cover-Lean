import SmallCover.Draft.Tiles

/-! Thickening and scaling for any finite union of mesh rectangles.
Degenerate input rectangles allow points and segments. -/
noncomputable section
namespace SmallCover.Draft.Mesh
open Set
variable {K : ℕ} {S : Set Rect}

def ordered (S : Set Rect) := ∀ e ∈ S, e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2
def thick (K : ℕ) (e : Rect) : Rect :=
  ((8*K*e.1.1-1,8*K*e.1.2-1),(8*K*e.2.1+1,8*K*e.2.2+1))

theorem expanded_axis (hk : 0 < K) {a b : ℤ} (h : a ≤ b) (u : ℝ) :
    (∃ z ∈ Icc (a:ℝ) b, |u-z| ≤ radius K) ↔
      8*(K:ℝ)*u ∈ Icc ((8*(K:ℤ)*a-1:ℤ):ℝ) ((8*(K:ℤ)*b+1:ℤ):ℝ) := by
  have w : 0 < 8*(K:ℝ) := by positivity
  have hab : (a:ℝ) ≤ b := by exact_mod_cast h
  simp only [mem_Icc,abs_le,radius,Int.cast_sub,Int.cast_add,Int.cast_mul,
    Int.cast_ofNat,Int.cast_natCast,Int.cast_one]
  have bounds (z : ℝ) :
      -(1/(8*K:ℝ)) ≤ u-z ∧ u-z ≤ 1/(8*K:ℝ) ↔
        8*(K:ℝ)*z-1 ≤ 8*(K:ℝ)*u ∧ 8*(K:ℝ)*u ≤ 8*(K:ℝ)*z+1 := by
    rw [neg_le,le_div_iff₀ w,le_div_iff₀ w]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨z,⟨lo,hi⟩,hz⟩
    have := (bounds z).mp hz
    have := mul_le_mul_of_nonneg_left lo w.le
    have := mul_le_mul_of_nonneg_left hi w.le
    constructor <;> linarith
  · intro hh
    rcases le_total u (a:ℝ) with hu|hu
    · exact ⟨a,⟨le_rfl,hab⟩,(bounds _).mpr ⟨hh.1,
        (mul_le_mul_of_nonneg_left hu w.le).trans (by linarith)⟩⟩
    rcases le_total u (b:ℝ) with hv|hv
    · exact ⟨u,⟨hu,hv⟩,(bounds _).mpr ⟨by linarith,by linarith⟩⟩
    · exact ⟨b,⟨hab,le_rfl⟩,(bounds _).mpr ⟨(show 8*(K:ℝ)*b-1 ≤ 8*(K:ℝ)*b by linarith).trans
        (mul_le_mul_of_nonneg_left hv w.le),hh.2⟩⟩

theorem scaled_rectangles (hk : 0 < K) (h : ordered S) :
    scaled K (material S) = material (thick K '' S) := by
  ext p
  simp only [scaled,stretch,Set.mem_image,grow,Set.mem_setOf_eq,material,
    Set.biUnion_image,Set.mem_iUnion,exists_prop]
  constructor
  · rintro ⟨u,⟨v,⟨e,he,hv⟩,a,b⟩,rfl⟩
    exact ⟨thick K e,⟨e,he,rfl⟩,(expanded_axis hk (h e he).1 _).mp ⟨v.1,hv.1,a⟩,
      (expanded_axis hk (h e he).2 _).mp ⟨v.2,hv.2,b⟩⟩
  · rintro ⟨_,⟨e,he,rfl⟩,hp⟩
    have w : (8*(K:ℝ)) ≠ 0 := by positivity
    let u : Plane := (p.1/(8*K:ℝ),p.2/(8*K:ℝ))
    have a : 8*(K:ℝ)*u.1 = p.1 := mul_div_cancel₀ _ w
    have b : 8*(K:ℝ)*u.2 = p.2 := mul_div_cancel₀ _ w
    have hx := hp.1
    have hy := hp.2
    rw [← a] at hx
    rw [← b] at hy
    obtain ⟨x,hx,hx'⟩ := (expanded_axis hk (h e he).1 u.1).mpr hx
    obtain ⟨y,hy,hy'⟩ := (expanded_axis hk (h e he).2 u.2).mpr hy
    exact ⟨u,⟨(x,y),⟨e,he,hx,hy⟩,hx',hy'⟩,Prod.ext a b⟩

def positive (S : Set Rect) := ∀ e ∈ S, e.1.1 < e.2.1 ∧ e.1.2 < e.2.2

theorem positive_thick (K : ℕ) (h : ordered S) : positive (thick K '' S) := by
  rintro _ ⟨e,he,rfl⟩
  have a := mul_le_mul_of_nonneg_left (h e he).1 (show 0 ≤ 8*(K:ℤ) by omega)
  have b := mul_le_mul_of_nonneg_left (h e he).2 (show 0 ≤ 8*(K:ℤ) by omega)
  dsimp [thick]
  omega

theorem regular_boxes (fin : S.Finite) (h : positive S) :
    closure (interior (material S)) = material S := by
  have closed : IsClosed (material S) := fin.isClosed_biUnion fun e _ => isClosed_Icc.prod isClosed_Icc
  apply Set.Subset.antisymm (closure_minimal interior_subset closed)
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
  have ax : (e.1.1:ℝ) < e.2.1 := by exact_mod_cast (h e he).1
  have ay : (e.1.2:ℝ) < e.2.2 := by exact_mod_cast (h e he).2
  have g : closure (interior (box e)) = box e := by
    unfold box
    rw [interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,closure_Ioo ax.ne,closure_Ioo ay.ne]
  have inc : box e ⊆ material S := fun _ w => mem_iUnion₂.mpr ⟨e,he,w⟩
  exact closure_mono (interior_mono inc) (g.symm ▸ hp : p ∈ closure (interior (box e)))

theorem integer_column {a b : ℤ} (h : a < b) {x : ℝ} (hx : x ∈ Icc (a:ℝ) b) :
    ∃ j : ℤ, (j:ℝ) ≤ x ∧ x ≤ (j:ℝ)+1 ∧ a ≤ j ∧ j+1 ≤ b := by
  rcases hx.2.eq_or_lt with e|lt
  · refine ⟨b-1,?_,?_,by omega,by omega⟩ <;> push_cast <;> linarith
  exact ⟨⌊x⌋,Int.floor_le _,(Int.lt_floor_add_one _).le,Int.le_floor.mpr hx.1,
    Int.add_one_le_of_lt (Int.floor_lt.mpr lt)⟩

theorem columnar_boxes (h : positive S) : Columnar (material S) := by
  intro p hp
  obtain ⟨e,he,hp⟩ := mem_iUnion₂.mp hp
  obtain ⟨j,a,b,l,r⟩ := integer_column (h e he).1 hp.1
  refine ⟨j,a,b,?_⟩
  intro s hs hs'
  have l' : (e.1.1:ℝ) ≤ j := by exact_mod_cast l
  have r' : (j:ℝ)+1 ≤ e.2.1 := by exact_mod_cast r
  exact mem_iUnion₂.mpr ⟨e,he,⟨by dsimp; linarith,by dsimp; linarith⟩,hp.2⟩

theorem thick_properties (hk : 0 < K) (fin : S.Finite) (h : ordered S) :
    closure (interior (scaled K (material S))) = scaled K (material S) ∧
      Columnar (scaled K (material S)) := by
  rw [scaled_rectangles hk h]
  exact ⟨regular_boxes (fin.image _) (positive_thick K h),columnar_boxes (positive_thick K h)⟩

theorem opposite_sides (K : ℕ) (a b : ℤ) :
    8*(K:ℤ)*a-1 ≠ 8*(K:ℤ)*b+1 := by
  intro e
  have g : 8*(K:ℤ)*(a-b) = 2 := by rw [mul_sub]; omega
  have d : (8:ℤ) ∣ 2 := ⟨K*(a-b), by rw [← mul_assoc,g]⟩
  revert d
  decide
end SmallCover.Draft.Mesh
