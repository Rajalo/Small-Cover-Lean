import SmallCover.Draft.Planar
import SmallCover.Draft.Shifts

/-! Section 7. Rounding a real benchmark into the finite DP and
aggregating local comparisons over the two-dimensional shifts. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Planar
open Sweep Shifts

theorem one_axis {N q : ℕ} {u x : ℝ} (hp : 0 < x) (hn : x < N)
    (hl : u ≤ x) (hr : x ≤ u+q) :
    ∃ c : Fin (N+q), ∀ y : ℝ, u ≤ y → y ≤ u+q →
      coord q c ≤ y ∧ y ≤ coord q c + ((q:ℝ)+1) := by
  have ha : -(q:ℤ) ≤ ⌊u⌋ := Int.le_floor.mpr (by push_cast; linarith)
  have hb : ⌊u⌋ < (N:ℤ) := Int.floor_lt.mpr (by push_cast; linarith)
  let c : Fin (N+q) := ⟨(⌊u⌋+(q:ℤ)).toNat,by omega⟩
  have he : (c.val : ℤ) = ⌊u⌋+(q:ℤ) := by simp only [c]; omega
  have he' : (c.val : ℝ) = (⌊u⌋ : ℝ)+q := by exact_mod_cast he
  refine ⟨c,?_⟩
  intro y hy hy'
  unfold coord
  constructor <;> linarith [Int.floor_le u,Int.lt_floor_add_one u]

theorem local_budget {N q K : ℕ} (P : Set Plane) (hn : 0 < N)
    (benchmark : HasBoxes q (openDemand P N) K) :
    ∃ a ∈ table (grid P N q) N, a.2 ≤ K := by
  obtain ⟨u,hu⟩ := benchmark
  have round (i : Fin K) : ∃ c : Placement N q, ∀ p ∈ openDemand P N, Sq q (u i) p →
      Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p := by
    by_cases h : ∃ p ∈ openDemand P N, Sq q (u i) p
    · obtain ⟨p,⟨_,r,hr,s,hs,a,b,d,e⟩,h1,h2,h3,h4⟩ := h
      have hrr : (r:ℝ)+1 ≤ N := by exact_mod_cast hr
      have hss : (s:ℝ)+1 ≤ N := by exact_mod_cast hs
      obtain ⟨c,hc⟩ := one_axis (by linarith [Nat.cast_nonneg (α:=ℝ) r] : 0 < p.1)
        (by linarith : p.1 < (N:ℝ)) h1 h2
      obtain ⟨f,hf⟩ := one_axis (by linarith [Nat.cast_nonneg (α:=ℝ) s] : 0 < p.2)
        (by linarith : p.2 < (N:ℝ)) h3 h4
      refine ⟨(c,f),?_⟩
      rintro x _ ⟨l,r',b',t⟩
      exact ⟨(hc _ l r').1,(hc _ l r').2,hf _ b' t⟩
    exact ⟨(⟨0,by omega⟩,⟨0,by omega⟩),fun p hp hi => (h ⟨p,hp,hi⟩).elim⟩
  choose f hf using round
  let S := Finset.univ.image f
  apply (local_sweep P N q K).mpr
  refine ⟨S,?_,Finset.card_image_le.trans (by simp)⟩
  let R (c : Placement N q) := {p | Sq ((q:ℝ)+1) (corner (N:=N) (q:=q) c) p}
  have closed : IsClosed (⋃ c ∈ S, R c) := isClosed_biUnion_finset fun _ _ =>
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd continuous_const)))
  have sub : openDemand P N ⊆ ⋃ c ∈ S, R c := by
    intro p hp
    obtain ⟨i,hi⟩ := hu p hp
    exact Set.mem_iUnion₂.mpr ⟨f i,Finset.mem_image_of_mem _ (Finset.mem_univ _),hf i p hp hi⟩
  intro p hp
  simpa only [Set.mem_iUnion,exists_prop,R,Set.mem_setOf_eq] using closure_minimal sub closed hp

abbrev Shift (M : ℕ) := Fin M × Fin M
abbrev Tile := ℤ × ℤ
def touches {M : ℕ} (x y : ℝ) (s : Shift M) (t : Tile) :=
  meets x s.1 t.1 ∧ meets y s.2 t.2

theorem tiles_bound {M : ℕ} (x y : ℝ) (s : Shift M) (D : Finset Tile) :
    ((D.filter (touches x y s)).card : ℝ) ≤ charge x s.1 * charge y s.2 := by
  let W := D.filter (touches x y s)
  have sub : W ⊆ (W.image Prod.fst).product (W.image Prod.snd) :=
    fun _ h => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h, Finset.mem_image_of_mem _ h⟩
  have ha := columns x s.1 (W.image Prod.fst) (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp ht).2.1)
  have hb := columns y s.2 (W.image Prod.snd) (by
    intro i hi
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp ht).2.2)
  have h := Finset.card_le_card sub
  erw [Finset.card_product] at h
  exact le_trans (by exact_mod_cast h : (W.card:ℝ) ≤
    ((W.image Prod.fst).card:ℝ)*(W.image Prod.snd).card)
    (mul_le_mul ha hb (by positivity) (charge_nonneg _ _))

theorem global_shift {J : Type*} [Fintype J] {M : ℕ} (x y : J → ℝ)
    (D : Shift M → Finset Tile) (cost : Shift M → Tile → ℕ)
    {η : ℝ} (hp : 0 < η) (hle : η ≤ 1) (hm : 8 ≤ η*M)
    (hc : ∀ s, ∀ t ∈ D s, (cost s t:ℝ) ≤ (1+η/4) *
      (Finset.univ.filter (fun j => touches (x j) (y j) s t)).card) :
    ∃ s, ((∑ t ∈ D s, cost s t : ℕ):ℝ) ≤ (1+η)*Fintype.card J := by
  apply average x y _ hp hle hm
  intro s
  rw [Nat.cast_sum]
  apply le_trans (Finset.sum_le_sum (hc s))
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ = ∑ j, (( (D s).filter (touches (x j) (y j) s)).card:ℝ) := by
      simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
      rw [Finset.sum_comm]
    _ ≤ _ := Finset.sum_le_sum fun j _ => tiles_bound _ _ _ _
end SmallCover.Draft.Planar
