import SmallCover.Draft.ShiftForms

/-! A finite square of integer indices contains every nonempty open tile. Its side may be exponentially large and only the logarithm is charged. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set
variable {n B q M : ℕ} {E : Fin n → Edge} {s : Offset} {P : Set Plane}

theorem within_bits {r : ℚ} (b : RatBits r B) : |(r:ℝ)| ≤ 2^B := by
  obtain ⟨z,d,rfl,h,g,_⟩ := b
  push_cast
  rw [abs_div,abs_of_pos (show (0:ℝ) < d by exact_mod_cast (by omega : 0 < d))]
  exact (div_le_self (abs_nonneg _) (by exact_mod_cast h)).trans (by exact_mod_cast g)

theorem polygon_bound (h : Boundary E P) (co : IsCompact P) (he : EdgeHeight E B)
    (i : Fin 2) (x : Plane) (hx : x ∈ P) : |xy x i| ≤ 2^B := by
  let f : Plane → ℝ := fun y => xy y i
  have op : IsOpenMap f := by
    fin_cases i
    · exact isOpenMap_fst
    exact isOpenMap_snd
  have cont : Continuous f := (continuous_apply i).comp xy.continuous
  have bound (y) (hy : y ∈ frontier P) : f y ∈ Icc (-(2:ℝ)^B) (2^B) := by
    obtain ⟨k,u,⟨a,b⟩,rfl⟩ := (h.edges y).mp hy
    have w : f (pt (E k) u) = (1-u)*(E k 0 i:ℝ)+u*(E k 1 i:ℝ) := by
      unfold f
      fin_cases i <;> simp [pt,xy] <;> ring
    rw [w]
    obtain ⟨l,r⟩ := abs_le.mp (within_bits (he k 0 i))
    obtain ⟨l',r'⟩ := abs_le.mp (within_bits (he k 1 i))
    constructor
    · linarith only [mul_le_mul_of_nonneg_left l (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left l' a]
    linarith only [mul_le_mul_of_nonneg_left r (sub_nonneg.mpr b),mul_le_mul_of_nonneg_left r' a]
  obtain ⟨y,hy,lo⟩ := co.exists_isMinOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨z,hz,hi⟩ := co.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  have sub : f '' interior P ⊆ Icc (f y) (f z) := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨lo (interior_subset hv),hi (interior_subset hv)⟩
  have g := interior_mono sub
  rw [(op _ isOpen_interior).interior_eq,interior_Icc] at g
  have l := bound y ⟨subset_closure hy,fun a => lt_irrefl _ (g ⟨y,a,rfl⟩).1⟩
  have r := bound z ⟨subset_closure hz,fun a => lt_irrefl _ (g ⟨z,a,rfl⟩).2⟩
  exact abs_le.mpr ⟨l.1.trans (lo hx),(hi hx).trans r.2⟩

def frame (B M : ℕ) := 2^(B+M+2)
theorem frame_positive (B M : ℕ) : 0 < frame B M := by unfold frame; positivity
def isShift (s : Offset) (M : ℕ) := ∀ i, 0 ≤ s i ∧ s i < M

theorem index_bound {z r : ℤ} {x : ℝ} (hx : |x| ≤ 2^B) (hr : 0 ≤ r ∧ r < M)
    (lo : (r:ℝ)+M*z < x) (hi : x < (r:ℝ)+M*z+M) :
    |z| ≤ (frame B M:ℤ) := by
  have e : 2^B + 2*M ≤ frame B M := by
    have l : 2^B ≤ (2:ℕ)^(B+M) := by gcongr <;> omega
    have u : M ≤ (2:ℕ)^(B+M) := (Nat.lt_two_pow_self (n:=M)).le.trans (by gcongr <;> omega)
    rw [frame,pow_add]; norm_num; omega
  have l : r + (M:ℤ)*z < 2^B := by exact_mod_cast lo.trans_le (abs_le.mp hx).2
  have u : -(2:ℤ)^B < r + (M:ℤ)*z + M := by exact_mod_cast (abs_le.mp hx).1.trans_lt hi
  have m : 1 ≤ (M:ℤ) := by omega
  have e' : (2:ℤ)^B+2*M ≤ frame B M := by exact_mod_cast e
  rcases le_total 0 z with a|a
  · rw [abs_of_nonneg a]; have := mul_le_mul_of_nonneg_right m a; omega
  rw [abs_of_nonpos a]; have := mul_le_mul_of_nonpos_right m a; omega


def codeAt (H : ℕ) (z : Index 2) : RawTranslation := ((H:ℤ),z 0,z 1,0)
theorem all_origins (h : Boundary E P) (co : IsCompact P) (he : EdgeHeight E B)
    (hs : isShift s M) (hq : 0 < q) (z : Index 2)
    (meet : (interior (tileXY (shiftAt s M (codeAt (frame B M) z)) q P) ∩
      district (M*q)).Nonempty) : codeAt (frame B M) z ∈ origins (frame B M) := by
  obtain ⟨y,hy,hd⟩ := meet
  obtain ⟨_,⟨x,hx,rfl⟩,rfl⟩ := interior_subset hy
  have g (i : Fin 2) : |z i| ≤ (frame B M:ℤ) := by
    have v := hd i
    have w : xy (move (shiftAt s M (codeAt (frame B M) z)) q x) i =
        (q:ℝ)*(xy x i-((s i:ℝ)+M*z i)) := by
      fin_cases i <;> simp [move,shiftAt,codeAt,xy]
    rw [w,Nat.cast_mul,mul_comm (M:ℝ) (q:ℝ)] at v
    have qp : (0:ℝ) < q := by positivity
    exact index_bound (polygon_bound h co he i x hx) (hs i)
      (sub_pos.mp (pos_of_mul_pos_right v.1 qp.le))
      (sub_lt_iff_lt_add'.mp (lt_of_mul_lt_mul_left v.2 qp.le))
  exact (origins_exact (frame_positive B M) _).mpr ⟨_,_,g 0,g 1,rfl⟩

end SmallCover.Draft.Reuse
