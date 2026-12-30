import SmallCover.Reweighting

/-!
# Conditional local-cover theorem

This foundational reduction takes a net oracle as an explicit hypothesis.
Later modules derive that oracle from the checked spatial trace theorem.
-/

noncomputable section
open scoped BigOperators Classical

namespace SmallCover

variable {Point Candidate : Type*} [Fintype Candidate]
  [Nonempty Candidate]

theorem cover_exists_of_net_oracle
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k b s : ℕ) (hk : 0 < k) (hb : 0 < b)
    (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Finset Candidate) (hcover : Covers hit demand O) (hsize : O.card ≤ k)
    (netOracle : ∀ c : Candidate → ℕ,
      ∃ S : Finset Candidate, S.card ≤ s ∧ IsNet hit demand k c S) :
    ∃ S : Finset Candidate, S.card ≤ s ∧ Covers hit demand S := by
  by_contra hno
  have traces : ∀ t : ℕ, ∃ c, LightTrace hit demand k t c := by
    intro t
    induction t with
    | zero => exact ⟨fun _ => 0, LightTrace.zero⟩
    | succ t ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨S, hs, hnet⟩ := netOracle c
      have hn : ¬ Covers hit demand S := fun h => hno ⟨S, hs, h⟩
      unfold Covers at hn
      push_neg at hn
      obtain ⟨x, hx, hmiss⟩ := hn
      have hm : ¬ ∃ f ∈ S, hit f x := by
        rintro ⟨f, hf, hfx⟩
        exact hmiss f hf hfx
      have hlight := net_missed_is_light hit demand k c S hnet x hx hm
      exact ⟨bump hit c x, LightTrace.step hc x hx hlight.le⟩
  obtain ⟨c, hc⟩ := traces (8 * k * b)
  exact (Nat.lt_irrefl _) (trace_length_lt_cap hit demand k b hk hb hM O hcover hsize hc)

omit [Nonempty Candidate] in
/-- A sample that is a net either already covers or gives an accepted update. -/
theorem net_gives_cover_or_update
    (hit : Candidate → Point → Prop) (demand : Set Point)
    (k : ℕ) (c : Candidate → ℕ) (S : Finset Candidate)
    (hnet : IsNet hit demand k c S) :
    Covers hit demand S ∨
      ∃ x ∈ demand, (¬ ∃ f ∈ S, hit f x) ∧
        (2 * (k : ℝ)) * hitMass hit c x ≤ mass c := by
  by_cases h : Covers hit demand S
  · exact Or.inl h
  · right
    unfold Covers at h
    push_neg at h
    obtain ⟨x, hx, hm⟩ := h
    have hmiss : ¬ ∃ f ∈ S, hit f x := by
      rintro ⟨f, hf, hfx⟩
      exact hm f hf hfx
    exact ⟨x, hx, hmiss, (net_missed_is_light hit demand k c S hnet x hx hmiss).le⟩

end SmallCover
