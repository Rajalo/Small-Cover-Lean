import SmallCover.Draft.PlanarMarks

/-! Turn the input edge list into local, mesh-unit coordinates at any integral tile origin. Crossing parity is needed only for the original polygon. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set
variable {n B q : ℕ} {E : Fin n → Edge} {P : Set Plane}
abbrev Origin := Fin 2 → ℤ
def move (a : Origin) (q : ℕ) (x : Plane) : Plane :=
  (q*(x.1-a 0),q*(x.2-a 1))
def units (a : Origin) (h : 0 < q) : Plane ≃ₜ Plane where
  toFun := move a q
  invFun x := (x.1/q + a 0,x.2/q + a 1)
  left_inv x := by
    have g : (q:ℝ) ≠ 0 := by positivity
    simp [move,mul_div_cancel_left₀ _ g]
  right_inv x := by
    have g : (q:ℝ) ≠ 0 := by positivity
    simp [move,mul_div_cancel₀ _ g]
  continuous_toFun := by unfold move; fun_prop
  continuous_invFun := by fun_prop
def localEdge (a : Origin) (q : ℕ) (e : Edge) : Edge := fun v i => q*(e v i-a i)
def localList (a : Origin) (q : ℕ) (E : Fin n → Edge) := localEdge a q ∘ E
def localSet (a : Origin) (q : ℕ) (P : Set Plane) := move a q '' P

theorem scale_pt (a : Origin) (q : ℕ) (e : Edge) (t : ℝ) :
    move a q (pt e t) = pt (localEdge a q e) t := by
  simp [move,pt,localEdge]
  constructor <;> ring
theorem scale_segment (a : Origin) (q : ℕ) (e : Edge) :
    segment (localEdge a q e) = move a q '' segment e := by
  rw [segment,segment,image_image]
  simp only [scale_pt]

theorem scale_boundary (D : Boundary E P) (a : Origin) (h : 0 < q) :
    Boundary (localList a q E) (localSet a q P) := by
  change Boundary _ (units a h '' P)
  constructor
  · rw [← (units a h).image_interior,← (units a h).image_closure,D.regular]
  intro x
  rw [← (units a h).image_frontier]
  simp only [localList,Function.comp_apply,scale_segment]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨i,e⟩ := (D.edges _).mp hy
    exact ⟨i,y,e,rfl⟩
  rintro ⟨i,y,e,rfl⟩
  exact ⟨y,(D.edges _).mpr ⟨i,e⟩,rfl⟩

theorem scale_up (a : Origin) (h : 0 < q) (e : Edge) (x : Plane) :
    up (localEdge a q e) (move a q x) ↔ up e x := by
  have hq : (0:ℝ) < q := by positivity
  simp only [up,scale_segment,Set.exists_mem_image,move,mul_right_inj' hq.ne',
    sub_left_inj, mul_lt_mul_iff_of_pos_left hq, sub_lt_sub_iff_right]

theorem scale_parity (D : PolygonParity E P) (a : Origin) (h : 0 < q) :
    PolygonParity (localList a q E) (localSet a q P) := by
  intro x off good
  obtain ⟨y,rfl⟩ := (units a h).surjective x
  change units a h y ∉ frontier (units a h '' P) at off
  rw [← (units a h).image_frontier] at off
  have oo : y ∉ frontier P := fun u => off (mem_image_of_mem _ u)
  have gg : ∀ k v, y.1 ≠ (E k v 0:ℝ) := by
    intro k v e
    apply good k v
    change (q:ℝ)*(y.1-a 0) = ((q*(E k v 0-a 0):ℚ):ℝ)
    rw [e]; push_cast; rfl
  have r : Finset.univ.filter (fun i => up (localList a q E i) (units a h y)) =
      Finset.univ.filter (fun i => up (E i) y) := by
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    exact and_congr_right' (scale_up a h (E i) y)
  change _ ↔ units a h y ∈ interior (units a h '' P)
  rw [r,← (units a h).image_interior,(units a h).injective.mem_set_image]
  exact D y oo gg

def originBits (a : Origin) (B : ℕ) := ∀ i, |a i| ≤ (2:ℤ)^B
def localBits (B q : ℕ) := q+(B+B+1)
theorem scale_height (he : EdgeHeight E B) {a : Origin} (hb : originBits a B) (q : ℕ) :
    EdgeHeight (localList a q E) (localBits B q) := by
  have m : RatBits (q:ℚ) q := by
    have e : |(q:ℤ)| ≤ (2:ℤ)^q := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self (n:=q)).le
    simpa using ratBits_integer q q e
  exact fun i v j => m.mul ((he i v j).sub (ratBits_integer _ _ (hb j)))

end SmallCover.Draft.Ray
