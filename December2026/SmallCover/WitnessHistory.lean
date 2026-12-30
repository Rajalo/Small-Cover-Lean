import SmallCover.BucketSampling

/-! Every accepted doubling history is represented by its indexed witness
sequence, including repeated points. Thus the geometric bucket law applies
to the actual verified search states, not just to arbitrary sample weights. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

def historyExponent {Point Candidate : Type*} {t : ℕ}
    (hit : Candidate → Point → Prop) (w : Fin t → Point) (c : Candidate) : ℕ :=
  ∑ i, if hit c (w i) then 1 else 0

theorem historyExponent_snoc {Point Candidate : Type*} {t : ℕ}
    (hit : Candidate → Point → Prop) (w : Fin t → Point) (x : Point) (c : Candidate) :
    historyExponent hit (Fin.snoc w x) c = historyExponent hit w c + if hit c x then 1 else 0 := by
  unfold historyExponent
  rw [Fin.sum_univ_castSucc]
  simp

theorem lightTrace_has_history {Point Candidate : Type*} [Fintype Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k : ℕ)
    {t : ℕ} {c : Candidate → ℕ} (h : LightTrace hit demand k t c) :
    ∃ w : Fin t → Point, (∀ i, w i ∈ demand) ∧ ∀ f, c f = historyExponent hit w f := by
  induction h with
  | zero =>
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun _ => by simp [historyExponent]⟩
  | @step t c prior x hx light ih =>
    obtain ⟨w,hw,hc⟩ := ih
    refine ⟨Fin.snoc w x,?_,fun f => ?_⟩
    · intro i
      exact Fin.lastCases (by simpa) (fun j => by simpa using hw j) i
    · rw [historyExponent_snoc]
      simp only [bump,hc]

theorem encoded_trace_bucket_mass {J : Type*} [Fintype J] [DecidableEq J]
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P U : Set Point3)
    (hP : Cellwise (affineCell f b) P) (H k : ℕ) {t : ℕ}
    {c : EncodedCandidate f b P H → ℕ}
    (h : LightTrace (fun d x => x ∈ encodedPiece d) U k t c) :
    ∃ w : Fin t → Point3, (∀ i, w i ∈ U) ∧
      mass c = ∑ B : GeometricBucket f b w P,
        (bucketCount (candidateBucket f b w P hP (H := H)) B : ℝ) *
          (2:ℝ)^(geometricBucketExponent f b w P B) := by
  obtain ⟨w,hw,hc⟩ := lightTrace_has_history _ U k h
  refine ⟨w,hw,?_⟩
  have he : c = fun d => witnessHitCount P w (encodedCorner d) (encodedBase d) := by
    funext d
    rw [hc]
    simp [historyExponent,witnessHitCount,encodedPiece]
  rw [he]
  exact geometric_bucket_mass f b w P hP H

end SmallCover
