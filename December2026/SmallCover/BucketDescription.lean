import SmallCover.QueryBits
import SmallCover.VerifierBits

/-! Combine the reconstructed verifier witnesses with the actual bucket-count
queries. Both the row count and coefficient height are explicit. No bound on
the cost of the supplied integer-point counter is assumed or concluded. -/
namespace SmallCover

theorem verifier_history_bits {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ) (bits L : ℕ) (hH : H ≤ 2^L)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hw : ∀ i, ∃ m, ∃ code : Fin m → TranslationCode H,
      ∃ σ : CoverPlaneIndex (Fin n) (Fin m) → AffineSign,
        w i = rationalCoverPoint A b 0 (fun c => rationalTranslationValue (code c)) σ) :
    ∀ i k, RatBits (w i k) (616*(max bits (L+1))+248) := by
  intro i k
  obtain ⟨m,code,σ,he⟩ := hw i
  rw [he]
  exact rationalCodeCoverPoint_bits A b code σ bits L hH hA hb k

/-- For any history built by direct code-overlay reconstruction, every query
of the exact sampling program has polynomially many rows and polynomial-height
integer coefficients. The common exponent is independent of history length;
only the row-count polynomial contains t. -/
theorem bucket_sampling_description {n t H : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ)
    (b : Fin n → ℚ) (w : Fin t → Fin 3 → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (B : ↥(rationalWitnessBuckets A b w inside))
    (count : ℕ → List IntegerRow4 → ℕ) (ticket bits L : ℕ) (hH : H ≤ 2^L)
    (hA : ∀ j k, RatBits (A j k) bits) (hb : ∀ j, RatBits (b j) bits)
    (hw : ∀ i, ∃ m, ∃ code : Fin m → TranslationCode H,
      ∃ σ : CoverPlaneIndex (Fin n) (Fin m) → AffineSign,
        w i = rationalCoverPoint A b 0 (fun c => rationalTranslationValue (code c)) σ) :
    let rows := witnessBucketRows (H := H) A b w inside B
    let queries := selectCountQueries (fun lo hi => count H (rows++translationIndexRows H lo hi))
      (translationIndexDepth H) 0 ticket
    let u := 616*(max bits (L+1))+248
    let C := max (max L (256*u+84)) (4*(L+2)+1)
    queries.length ≤ 4*(L+2) ∧
      ∀ q ∈ queries, (rows++translationIndexRows H q.1 q.2).length ≤
        10+2*(2*(n+3*t+6)+1)^8 ∧
        ∀ row ∈ rows++translationIndexRows H q.1 q.2, row.Bits C := by
  dsimp only
  have hu : bits ≤ 616*(max bits (L+1))+248 := by omega
  have hh := verifier_history_bits A b w bits L hH hA hb hw
  have hr := witnessBucketRows_bits A b w inside B _ L hH
    (fun j k => (hA j k).mono hu) (fun j => (hb j).mono hu) hh
  constructor
  · rw [selectCountQueries_length,selectCountCalls_eq]
    exact translationIndexDepth_bits hH
  · intro q hq
    constructor
    · have hl := witnessBucketRows_length (H := H) A b w inside B
      simp only [List.length_append,translationIndexRows,List.length_cons,List.length_nil]
      omega
    · exact sampling_query_rows_bits count H L _ hH _ hr ticket q hq

end SmallCover
