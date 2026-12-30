import SmallCover.Draft.HistoryMass

/-! Each candidate in a chosen bucket corresponds to exactly one integer ticket, including when the same rational corner has several encodings. Both rejection loops are accounted for. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.History
set_option maxHeartbeats 2200000

open Finset Lattice
variable {n t s H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
  (w : Fin t → Fin 3 → ℚ) (inside : (Fin n → AffineSign) → Bool)
  {f : Fin n → Point3 →L[ℝ] ℝ} (hf : spatialMatrix f = fun j k => (A j k : ℝ))

open Trials
variable (F : Counter)
include hf in
def draw (H : ℕ) (B : Bin A b w inside) (i : Fin (freq A b w inside F H B)) :
    Code f b inside H := by
  let u := latticeSampleMap F.count F.exactCount H (witnessBucketRows A b w inside B) i
  have r := (witnessBucketRows_correct (H:=H) A b w inside B u.val).mp
    (mem_filter.mp u.property).2
  exact candidateFromCellTranslation A b w inside hf B ⟨u.val,(mem_filter.mp r).1⟩
    (mem_filter.mp r).2

theorem ticket_unique (B : Bin A b w inside) (c : Code f b inside H)
    (g : computedCandidateBucket A b w inside hf c = B) :
    ∃! i, draw A b w inside hf F H B i = c := by
  have m := (computedBucket_eq_iff A b w inside hf B c).mp g
  let r := witnessBucketRows (H:=H) A b w inside B
  have k : c.1.val ∈ rowCodeSet H r := by
    exact mem_filter.mpr ⟨c.1.property,(witnessBucketRows_correct A b w inside B _).mpr
      (mem_filter.mpr ⟨c.1.property,m.1⟩)⟩
  obtain ⟨i,e⟩ := (latticeSampleMap_bijective F.count F.exactCount H r).2 ⟨c.1.val,k⟩
  have h : draw A b w inside hf F H B i = c := by
    let y := draw A b w inside hf F H B i
    have eq : y.1 = c.1 := Subtype.ext (congrArg (fun z : ↥(rowCodeSet H r) => z.val) e)
    have z : y.2.val.val = c.2.val.val := m.2.symm
    change y = c
    clear_value y
    rcases y with ⟨a,s₁⟩
    rcases c with ⟨b',s₂⟩
    change a = b' at eq
    subst b'
    exact congrArg (Sigma.mk a) (Subtype.ext (Subtype.ext z))
  refine ⟨i,h,fun j hj => ?_⟩
  apply (latticeSampleMap_bijective F.count F.exactCount H r).1
  exact Subtype.ext (congrArg (fun z : Code f b inside H => z.1.val) (hj.trans h.symm))

theorem draw_law [Nonempty (Code f b inside H)] (c : Code f b inside H) :
    let key := computedCandidateBucket (H:=H) A b w inside hf
    let W := result A b w inside F H
    let B := key c
    let N := freq A b w inside F H B
    let value := fun u => freq A b w inside F H u * 2^score A b w inside u
    let copies : ℕ := ∑ i ∈ range W, if chooseBucket value univ.toList i = some B then 1 else 0
    0 < W ∧ 0 < N ∧ (∃! j, draw A b w inside hf F H B j = c) ∧
      (copies:ℝ) * (∑' t : ℕ, reject W ^ t * (1/(2:ℝ)^Nat.clog 2 W)) *
        (∑' t : ℕ, reject N ^ t * (1/(2:ℝ)^Nat.clog 2 N)) =
        (doublingDistribution (rate (f:=f) (H:=H) b w inside)).mass c := by
  intro key W B N value copies
  obtain ⟨a,d,g⟩ := word_law key (freq A b w inside F H) (score A b w inside)
    (bucket_rows_count A b w inside hf F.count F.exactCount) c
  have e : (fun y => score A b w inside (key y)) = rate b w inside :=
    funext (rate_exact A b w inside hf)
  rw [e] at g
  exact ⟨a,d,ticket_unique A b w inside hf F B c rfl,g⟩

end SmallCover.Draft.History
