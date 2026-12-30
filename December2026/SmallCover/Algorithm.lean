import SmallCover.NetReduction

/-!
# An oracle-based verified search

This is a finite-fuel, noncomputable specification. The step oracle returns
either a certified small cover or a certified light uncovered demand. It
models accepted updates, not unsuccessful random sampling attempts.
-/

noncomputable section
open scoped Classical

namespace SmallCover

variable {Point Candidate : Type*} [Fintype Candidate]

abbrev CoverResult (hit : Candidate → Point → Prop) (demand : Set Point) (s : ℕ) :=
  {S : Finset Candidate // S.card ≤ s ∧ Covers hit demand S}

abbrev StepOracle (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ) :=
  (c : Candidate → ℕ) →
    Sum (CoverResult hit demand s)
      {x : Point // x ∈ demand ∧ (2 * (k : ℝ)) * hitMass hit c x ≤ mass c}

/-- The construction uses exact coverage and witness choice as mathematical
operations. Their efficient implementation is not part of this theorem. -/
def stepFromNet (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (nets : ∀ c : Candidate → ℕ,
      ∃ S : Finset Candidate, S.card ≤ s ∧ IsNet hit demand k c S) :
    StepOracle hit demand k s := by
  intro c
  let S := Classical.choose (nets c)
  have hs : S.card ≤ s := (Classical.choose_spec (nets c)).1
  have hn : IsNet hit demand k c S := (Classical.choose_spec (nets c)).2
  by_cases hc : Covers hit demand S
  · exact Sum.inl ⟨S, hs, hc⟩
  · have hupdate := (net_gives_cover_or_update hit demand k c S hn).resolve_left hc
    let x := Classical.choose hupdate
    have hx := Classical.choose_spec hupdate
    exact Sum.inr ⟨x, hx.1, hx.2.2⟩

def verifiedSearch (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (oracle : StepOracle hit demand k s) :
    ℕ → (Candidate → ℕ) → Option (CoverResult hit demand s)
  | 0, _ => none
  | fuel + 1, c => match oracle c with
    | Sum.inl result => some result
    | Sum.inr x => verifiedSearch hit demand k s oracle fuel (bump hit c x.val)

theorem search_none_extends_trace
    (hit : Candidate → Point → Prop) (demand : Set Point) (k s : ℕ)
    (oracle : StepOracle hit demand k s)
    (fuel t : ℕ) (c : Candidate → ℕ) (ht : LightTrace hit demand k t c)
    (hn : verifiedSearch hit demand k s oracle fuel c = none) :
    ∃ c', LightTrace hit demand k (t + fuel) c' := by
  induction fuel generalizing t c with
  | zero => exact ⟨c, by simpa using ht⟩
  | succ fuel ih =>
    cases ho : oracle c with
    | inl result => simp [verifiedSearch, ho] at hn
    | inr x =>
      have hn' : verifiedSearch hit demand k s oracle fuel (bump hit c x.val) = none := by
        simpa [verifiedSearch, ho] using hn
      have ht' := LightTrace.step ht x.val x.property.1 x.property.2
      obtain ⟨c', hc'⟩ := ih (t + 1) (bump hit c x.val) ht' hn'
      exact ⟨c', by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hc'⟩

/-- With a feasible budget k, every certified-step oracle succeeds within
8*k*b calls. This theorem does not count rejected random samples. -/
theorem verifiedSearch_succeeds [Nonempty Candidate]
    (hit : Candidate → Point → Prop) (demand : Set Point) (k b s : ℕ)
    (hk : 0 < k) (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    (oracle : StepOracle hit demand k s) :
    ∃ result : CoverResult hit demand s,
      verifiedSearch hit demand k s oracle (8 * k * b) (fun _ => 0) = some result := by
  cases h : verifiedSearch hit demand k s oracle (8 * k * b) (fun _ => 0) with
  | some result => exact ⟨result, rfl⟩
  | none =>
    obtain ⟨c, hc⟩ := search_none_extends_trace hit demand k s oracle
      (8 * k * b) 0 (fun _ => 0) LightTrace.zero h
    have hc' : LightTrace hit demand k (8 * k * b) c := by simpa using hc
    exact False.elim ((Nat.lt_irrefl _) (trace_length_lt_cap hit demand k b hk hb hM
      O hcover hsize hc'))

end SmallCover
