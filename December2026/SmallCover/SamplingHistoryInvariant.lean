import SmallCover.WitnessHistory
import SmallCover.RandomizedSearch

/-! A witness-property invariant for the actual randomized-search transition.
It handles failed heavy-witness trials, accepted updates, repeated witnesses,
and absorbing successful states. The trial sequence may be arbitrary. -/
noncomputable section
open scoped Classical
namespace SmallCover

def SamplingWitnessInvariant {Point Candidate : Type*} [Fintype Candidate]
    {hit : Candidate → Point → Prop} {demand : Set Point} {k s : ℕ}
    (R : Point → Prop) : SamplingState hit demand k s → Prop
  | .inl _ => True
  | .inr a => ∃ w : Fin a.val.1 → Point,
      (∀ i, w i ∈ demand ∧ R (w i)) ∧
      ∀ c, a.val.2 c = historyExponent hit w c

theorem samplingWitnessInvariant_initial {Point Candidate : Type*} [Fintype Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ) (R : Point → Prop) :
    SamplingWitnessInvariant R (initialSamplingState hit demand k s) := by
  refine ⟨Fin.elim0,fun i => Fin.elim0 i,fun c => ?_⟩
  simp [historyExponent]

theorem samplingWitnessInvariant_next {Point Candidate : Type*} [Fintype Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (verify : SampleVerifier hit demand s) (R : Point → Prop)
    (hverify : ∀ sample x, verify sample = .inr x → R x.val)
    (state : SamplingState hit demand k s) (sample : Fin s → Candidate)
    (hstate : SamplingWitnessInvariant R state) :
    SamplingWitnessInvariant R (samplingNext hit demand k s verify state sample) := by
  cases state with
  | inl result => trivial
  | inr a =>
    obtain ⟨w,hw,hc⟩ := hstate
    cases hv : verify sample with
    | inl result => simp [samplingNext,hv,SamplingWitnessInvariant]
    | inr witness =>
      have hR := hverify sample witness hv
      by_cases hl : (2*(k : ℝ))*hitMass hit a.val.2 witness.val ≤ mass a.val.2
      · simp only [samplingNext,hv,dif_pos hl,SamplingWitnessInvariant]
        refine ⟨Fin.snoc w witness.val,?_,fun c => ?_⟩
        · intro i
          exact Fin.lastCases (by simpa using And.intro witness.property.1 hR)
            (fun j => by simpa using hw j) i
        · rw [historyExponent_snoc]
          simp only [bump,hc]
      · simpa only [samplingNext,hv,dif_neg hl,SamplingWitnessInvariant] using
          And.intro hw hc |> Exists.intro w

def samplingRun {Point Candidate : Type*} [Fintype Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (verify : SampleVerifier hit demand s) :
    SamplingState hit demand k s → List (Fin s → Candidate) → SamplingState hit demand k s
  | state, [] => state
  | state, sample::rest => samplingRun hit demand k s verify
      (samplingNext hit demand k s verify state sample) rest

theorem samplingWitnessInvariant_run {Point Candidate : Type*} [Fintype Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (verify : SampleVerifier hit demand s) (R : Point → Prop)
    (hverify : ∀ sample x, verify sample = .inr x → R x.val)
    (trials : List (Fin s → Candidate)) (state : SamplingState hit demand k s)
    (hstate : SamplingWitnessInvariant R state) :
    SamplingWitnessInvariant R (samplingRun hit demand k s verify state trials) := by
  induction trials generalizing state with
  | nil => exact hstate
  | cons sample rest ih =>
    exact ih _ (samplingWitnessInvariant_next hit demand k s verify R hverify state sample hstate)

end SmallCover
