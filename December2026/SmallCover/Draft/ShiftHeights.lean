import SmallCover.Draft.OriginFrame
import SmallCover.Draft.CountingCost

/-! Uniform coefficient and index sizes for the affine translation and the sign queries. B denotes the endpoint height in bits. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Ray Logic Grid Exchange Set DistrictData
variable {n N M q B H : ℕ} {E : Fin n → Edge} {s : Offset} {t : RawTranslation}
def placeWidth (B M : ℕ) := B+2*M+3
theorem shift_bits (hs : isShift s M) : originBits s M := by
  intro i
  rw [abs_of_nonneg (hs i).1]
  exact (hs i).2.le.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=M)).le)

theorem placed_bits (hs : isShift s M) (ht : t ∈ origins (frame B M)) :
    originBits (shiftAt s M t) (placeWidth B M) := by
  obtain ⟨u,v,a,b,rfl⟩ := (origins_exact (frame_positive B M) _).mp ht
  have g (i : Fin 2) (z : ℤ) (h : |z| ≤ frame B M) :
      |s i+(M:ℤ)*z| ≤ (2:ℤ)^placeWidth B M := by
    have c : |(M:ℤ)| ≤ 2^M := by
      rw [abs_of_nonneg (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self (n:=M)).le
    have d := mul_le_mul c h (abs_nonneg _) (by positivity)
    rw [← abs_mul,frame,Nat.cast_pow,Nat.cast_ofNat,← pow_add] at d
    have p : |s i| ≤ 2^(M+(B+M+2)) :=
      (shift_bits hs i).trans (by gcongr <;> norm_num)
    rw [show placeWidth B M = M+(B+M+2)+1 by unfold placeWidth; omega,pow_succ]
    exact (abs_add_le _ _).trans (by omega)
  intro i
  fin_cases i
  · exact g _ _ a
  exact g _ _ b

def formWidth (B M N q : ℕ) := 12*B+4*M+N+2*q+16
theorem nat_height (x : ℕ) : RatBits (x:ℚ) x := by
  have h : |(x:ℤ)| ≤ 2^x := by
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (Nat.lt_two_pow_self (n:=x)).le
  simpa using ratBits_integer x x h

theorem forms_fit (he : EdgeHeight E B) (hs : isShift s M) (N q : ℕ) :
    let T := moving E s N M q (frame B M)
    let W := formWidth B M N q
    (∀ i j, RatBits (T.row i j) W) ∧ (∀ i, RatBits (T.bias i) W) ∧
      (∀ i j, RatBits (T.slope i j) W) := by
  intro T W
  have u (i) := ratBits_integer _ _ (shift_bits hs i)
  have a : RatBits ((frame B M:ℕ):ℚ) (B+M+2) := by
    have j : |(frame B M:ℤ)| ≤ 2^(B+M+2) := by
      rw [abs_of_nonneg (by positivity),frame]; push_cast; exact le_rfl
    simpa using ratBits_integer _ _ j
  have v := ((nat_height q).mul (nat_height M)).mul a
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) j
    · fin_cases j
      · exact (normal_bits he i).1.mono (by unfold W formWidth; omega)
      exact (normal_bits he i).2.1.mono (by unfold W formWidth; omega)
    change RatBits (gridRow i.1 j) W
    unfold gridRow
    split
    · exact ratBits_one.mono (Nat.zero_le _)
    exact ratBits_zero _
  · rintro (i|i)
    · obtain ⟨x,y,k⟩ := normal_bits he i
      exact ((nat_height q).mul ((k.add (x.mul (u 0))).add (y.mul (u 1)))).mono
        (by unfold W formWidth; omega)
    have r := Finset.mem_Icc.mp i.2.property
    have b : |i.2.val| ≤ ↑(N+q : ℕ) := by rw [abs_le]; omega
    have c : |i.2.val| ≤ 2^(N+q) :=
      b.trans (by exact_mod_cast (Nat.lt_two_pow_self (n:=N+q)).le)
    exact (ratBits_integer _ _ c).neg.mono (by unfold W formWidth; omega)
  rintro (i|i) j
  · obtain ⟨x,y,_⟩ := normal_bits he i
    fin_cases j
    · exact (v.mul x).mono (by unfold W formWidth; omega)
    · exact (v.mul y).mono (by unfold W formWidth; omega)
    exact ratBits_zero _
  exact ratBits_zero _

end SmallCover.Draft.Reuse
