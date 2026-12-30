import SmallCover.TranslationIndex

/-! A concrete exact sampler parameterized by an exact four-dimensional
integer-point counter. The only algorithmic hypothesis is the counter's
correctness; polynomial cost of that counter is NOT asserted as a theorem.
No enumeration of codes occurs in sampleLatticeCode. -/
open scoped Classical
namespace SmallCover

noncomputable def rowCodeSet (H : ℕ) (rows : List IntegerRow4) : Finset RawTranslation :=
  (validTranslations H).filter (fun e => integerRowsHold rows (rawTranslationVector e))

def ExactCodeCounter (count : ℕ → List IntegerRow4 → ℕ) : Prop :=
  ∀ H rows, count H rows = (rowCodeSet H rows).card

/-- Executable reference counter for small regression tests. This enumerates
all codes and is exponential in log H. It is NOT the proposed fast counter. -/
def enumeratingCodeCounter (H : ℕ) (rows : List IntegerRow4) : ℕ :=
  ((validTranslations H).filter (fun e =>
    rows.all (fun row => decide ((∑ j, row.normal j * rawTranslationVector e j) ≤ row.bound)) = true)).card

theorem enumeratingCodeCounter_exact : ExactCodeCounter enumeratingCodeCounter := by
  intro H rows
  unfold enumeratingCodeCounter rowCodeSet
  apply congrArg Finset.card
  ext e
  simp [integerRowsHold,IntegerRow4.holds]

noncomputable def rowIndexSet (H : ℕ) (rows : List IntegerRow4) : Finset ℕ :=
  (rowCodeSet H rows).image (translationIndex H)

theorem rowCodeSet_valid {H : ℕ} {rows : List IntegerRow4} {e : RawTranslation}
    (he : e ∈ rowCodeSet H rows) : e ∈ validTranslations H := (Finset.mem_filter.mp he).1

theorem rowIndexSet_card (H : ℕ) (rows : List IntegerRow4) :
    (rowIndexSet H rows).card = (rowCodeSet H rows).card := by
  classical
  apply Finset.card_image_of_injOn
  exact fun e he d hd h => translationIndex_injective H (rowCodeSet_valid he) (rowCodeSet_valid hd) h

theorem rowIndexSet_full_interval (H : ℕ) (rows : List IntegerRow4) :
    intervalMembers (rowIndexSet H rows) 0 (2^translationIndexDepth H) = rowIndexSet H rows := by
  apply Finset.filter_eq_self.mpr
  intro i hi
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
  exact ⟨Nat.zero_le _,translationIndex_bound H e (rowCodeSet_valid he)⟩

theorem counter_interval_exact (count : ℕ → List IntegerRow4 → ℕ)
    (hcount : ExactCodeCounter count) (H : ℕ) (rows : List IntegerRow4) (lo hi : ℕ) :
    count H (rows++translationIndexRows H lo hi) = intervalCount (rowIndexSet H rows) lo hi := by
  classical
  rw [hcount]
  unfold intervalCount
  apply Finset.card_bij (fun e _ => translationIndex H e)
  · intro e he
    obtain ⟨hv,hr⟩ := Finset.mem_filter.mp he
    obtain ⟨hr,hclip⟩ := (integerRowsHold_append _ _ _).mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨e,Finset.mem_filter.mpr ⟨hv,hr⟩,rfl⟩,(translationIndexRows_correct H lo hi e hv).mp hclip⟩
  · intro e he d hd h
    exact translationIndex_injective H (rowCodeSet_valid he) (rowCodeSet_valid hd) h
  · intro i hi
    obtain ⟨hi,hclip⟩ := Finset.mem_filter.mp hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hv,hr⟩ := Finset.mem_filter.mp he
    refine ⟨e,Finset.mem_filter.mpr ⟨hv,?_⟩,rfl⟩
    exact (integerRowsHold_append _ _ _).mpr
      ⟨hr,(translationIndexRows_correct H lo _ e hv).mpr hclip⟩

def sampleLatticeCode (count : ℕ → List IntegerRow4 → ℕ) (H : ℕ)
    (rows : List IntegerRow4) (ticket : ℕ) : RawTranslation :=
  decodeTranslationIndex H
    (selectByCounts (fun lo hi => count H (rows++translationIndexRows H lo hi))
      (translationIndexDepth H) 0 ticket)

theorem sampleLatticeCode_correct (count : ℕ → List IntegerRow4 → ℕ)
    (hcount : ExactCodeCounter count) (H : ℕ) (rows : List IntegerRow4)
    (ticket : ℕ) (ht : ticket < count H rows) :
    sampleLatticeCode count H rows ticket ∈ rowCodeSet H rows ∧
    translationIndex H (sampleLatticeCode count H rows ticket) =
      selectByCounts (fun lo hi => count H (rows++translationIndexRows H lo hi))
        (translationIndexDepth H) 0 ticket := by
  have hn : intervalCount (rowIndexSet H rows) 0 (0+2^translationIndexDepth H) = count H rows := by
    rw [zero_add,intervalCount,rowIndexSet_full_interval,rowIndexSet_card,hcount]
  have hc := selectByCounts_correct (rowIndexSet H rows)
    (fun lo hi => count H (rows++translationIndexRows H lo hi))
    (counter_interval_exact count hcount H rows) (translationIndexDepth H) 0 ticket (by omega)
  obtain ⟨e,he,hi⟩ := Finset.mem_image.mp hc.1
  have hs : sampleLatticeCode count H rows ticket = e := by
    unfold sampleLatticeCode
    rw [← hi,decodeTranslationIndex_index H e (rowCodeSet_valid he)]
  exact ⟨hs ▸ he,hs ▸ hi⟩

def latticeSampleMap (count : ℕ → List IntegerRow4 → ℕ) (hcount : ExactCodeCounter count)
    (H : ℕ) (rows : List IntegerRow4) (ticket : Fin (count H rows)) : ↥(rowCodeSet H rows) :=
  ⟨sampleLatticeCode count H rows ticket.val,
    (sampleLatticeCode_correct count hcount H rows ticket.val ticket.isLt).1⟩

theorem latticeSampleMap_injective (count : ℕ → List IntegerRow4 → ℕ)
    (hcount : ExactCodeCounter count) (H : ℕ) (rows : List IntegerRow4) :
    Function.Injective (latticeSampleMap count hcount H rows) := by
  intro r s h
  have hr := (sampleLatticeCode_correct count hcount H rows r.val r.isLt).2
  have hs := (sampleLatticeCode_correct count hcount H rows s.val s.isLt).2
  have hn : intervalCount (rowIndexSet H rows) 0 (0+2^translationIndexDepth H) = count H rows := by
    rw [zero_add,intervalCount,rowIndexSet_full_interval,rowIndexSet_card,hcount]
  have hrr := (selectByCounts_correct (rowIndexSet H rows) _
    (counter_interval_exact count hcount H rows) (translationIndexDepth H) 0 r.val (by omega)).2.2.2
  have hsr := (selectByCounts_correct (rowIndexSet H rows) _
    (counter_interval_exact count hcount H rows) (translationIndexDepth H) 0 s.val (by omega)).2.2.2
  have he := congrArg (fun c : ↥(rowCodeSet H rows) => translationIndex H c.val) h
  change translationIndex H (sampleLatticeCode count H rows r.val) =
    translationIndex H (sampleLatticeCode count H rows s.val) at he
  rw [hr,hs] at he
  apply Fin.ext
  exact hrr.symm.trans ((congrArg (intervalCount (rowIndexSet H rows) 0) he).trans hsr)

/-- Uniform tickets are in bijection with the original unreduced codes.
Empty cells give empty ticket spaces and need never be sampled. -/
theorem latticeSampleMap_bijective (count : ℕ → List IntegerRow4 → ℕ)
    (hcount : ExactCodeCounter count) (H : ℕ) (rows : List IntegerRow4) :
    Function.Bijective (latticeSampleMap count hcount H rows) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  exact ⟨latticeSampleMap_injective count hcount H rows,by simpa using hcount H rows⟩

theorem sampleLatticeCode_count_calls (count : ℕ → List IntegerRow4 → ℕ)
    {H L : ℕ} (hH : H ≤ 2^L) (rows : List IntegerRow4) (ticket : ℕ) :
    selectCountCalls (fun lo hi => count H (rows++translationIndexRows H lo hi))
      (translationIndexDepth H) 0 ticket ≤ 4*(L+2) := by
  rw [selectCountCalls_eq]
  exact translationIndexDepth_bits hH

end SmallCover
