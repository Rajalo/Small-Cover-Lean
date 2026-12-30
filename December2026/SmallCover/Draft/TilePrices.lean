import SmallCover.Draft.TranslatedCover
import SmallCover.Draft.TicketDraw

/-! Exact multiplicities of translated districts using the same four-dimensional integer counter. Fixing the denominator and final numerator embeds the planar origin grid without multiplicity. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse
set_option maxHeartbeats 2200000

open Finset
def locks (H : ℕ) : List IntegerRow4 :=
  [⟨![1,0,0,0],H⟩,⟨![-1,0,0,0],-(H:ℤ)⟩,⟨![0,0,0,1],0⟩,⟨![0,0,0,-1],0⟩]
def origins (H : ℕ) : Finset RawTranslation :=
  (validTranslations H).filter fun t => t.1 = H ∧ t.2.2.2 = 0
theorem locks_correct (H : ℕ) (t : RawTranslation) :
    integerRowsHold (locks H) (rawTranslationVector t) ↔ t.1 = H ∧ t.2.2.2 = 0 := by
  simp [locks,integerRowsHold,IntegerRow4.holds,Fin.sum_univ_succ,rawTranslationVector]
  omega

theorem origins_exact {H : ℕ} (hp : 0 < H) (t : RawTranslation) :
    t ∈ origins H ↔ ∃ x y : ℤ, |x| ≤ H ∧ |y| ≤ H ∧ t = ((H:ℤ),x,y,0) := by
  constructor
  · rcases t with ⟨d,x,y,z⟩
    simp only [origins,mem_filter,validTranslations,rawEncodings,Finset.product_eq_sprod,mem_product,mem_Icc,abs_le]
    intro h
    exact ⟨x,y,by omega,by omega,by rw [show d = H by omega,show z = 0 by omega]⟩
  · rintro ⟨x,y,hx,hy,rfl⟩
    simp only [origins,mem_filter,validTranslations,rawEncodings,Finset.product_eq_sprod,mem_product,mem_Icc]
    rw [abs_le] at hx hy
    repeat' first | constructor | omega

namespace Template
variable {J : Type} [Fintype J] (T : Template J)
def keys (r : Ev J) := (T.reps r).image T.key
def index (t : RawTranslation) := T.key (rawTranslationPoint t)
def inequalities (H : ℕ) (s : Ev J → AffineSign) :=
  locks H ++ parameterCellRows univ.toList T.matrix T.biasE s

theorem keys_bound (r : Ev J) : (T.keys r).card ≤ 4*(2*(2*Fintype.card J+1)^4+1)^3 :=
  card_image_le.trans (T.representative_bound r)
theorem key_mem (r : Ev J) (t : RawTranslation) : T.index t ∈ T.keys r := by
  obtain ⟨q,hq,g⟩ := T.representatives r (rawTranslationPoint t)
  exact mem_image.mpr ⟨q,hq,g⟩

theorem face_codes (H : ℕ) (s : Ev J → AffineSign) :
    rowCodeSet H (T.inequalities H s) = (origins H).filter (fun t => T.index t = s) := by
  ext t
  simp only [rowCodeSet,inequalities,origins,mem_filter,integerRowsHold_append,locks_correct]
  by_cases h : t ∈ validTranslations H
  · have hp : 0 < t.1 := (translationCode_denominator (H:=H) ⟨t,h⟩).1
    rw [parameterCellRows_correct _ (by simp) _ _ _ _ hp]
    simp only [index,key,and_assoc]
  · simp [h]

theorem price_exact (r : Ev J) (H : ℕ) (cost : (Ev J → AffineSign) → ℕ)
    (count : ℕ → List IntegerRow4 → ℕ) (hc : ExactCodeCounter count) :
    (∑ s ∈ T.keys r, count H (T.inequalities H s) * cost s) =
      ∑ t ∈ origins H, cost (T.index t) := by
  have h : ∀ t ∈ origins H, T.index t ∈ T.keys r := fun t _ => T.key_mem r t
  unfold ExactCodeCounter at hc
  simpa [hc,face_codes] using sum_fiberwise_of_maps_to' h cost

theorem expand_face (H : ℕ) (s : Ev J → AffineSign)
    (count : ℕ → List IntegerRow4 → ℕ) (hc : ExactCodeCounter count) :
    let f := latticeSampleMap count hc H (T.inequalities H s)
    Function.Injective (fun t => (f t).val) ∧
    ∀ u : RawTranslation, (∃ t, (f t).val = u) ↔ u ∈ origins H ∧ T.index u = s := by
  intro f
  obtain ⟨inj,surj⟩ := latticeSampleMap_bijective count hc H (T.inequalities H s)
  refine ⟨Subtype.val_injective.comp inj,?_⟩
  intro u
  have eq : u ∈ rowCodeSet H (T.inequalities H s) ↔ u ∈ origins H ∧ T.index u = s := by
    rw [face_codes,mem_filter]
  rw [← eq]
  constructor
  · rintro ⟨t,rfl⟩
    exact (f t).property
  · intro hu
    obtain ⟨t,e⟩ := surj ⟨u,hu⟩
    exact ⟨t,congrArg Subtype.val e⟩

theorem size_of_face (H : ℕ) (s : Ev J → AffineSign) :
    (T.inequalities H s).length ≤ 4+2*(2*Fintype.card J+1)^4 := by
  rw [inequalities,List.length_append]
  have a : (univ : Finset (Ev J)).toList.length ≤ (2*Fintype.card J+1)^4 := by
    rw [length_toList,card_univ]
    exact (Nat.le_succ _).trans (signEvents_card_bound (J:=J) 2)
  exact Nat.add_le_add_left ((parameterCellRows_length _ _ _ _).trans
    (Nat.mul_le_mul_left 2 a)) 4
end Template

end SmallCover.Draft.Reuse
