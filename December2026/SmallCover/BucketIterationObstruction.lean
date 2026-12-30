import SmallCover.WitnessHistory

/-! A limitation of the existing light-trace analysis, not a geometric lower
bound. Two hit-pattern buckets and a one-element optimal cover do not bound
the length of accepted light traces independently of code multiplicities. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

abbrev TwoBucketCandidate (N : ℕ) := Unit ⊕ Fin N

def twoBucketHit {N : ℕ} (c : TwoBucketCandidate N) (_ : Unit) : Prop :=
  c = Sum.inl ()

def twoBucketKey {N : ℕ} : TwoBucketCandidate N → Bool
  | .inl _ => true
  | .inr _ => false

def twoBucketExponent {N : ℕ} (t : ℕ) : TwoBucketCandidate N → ℕ
  | .inl _ => t
  | .inr _ => 0

theorem twoBucket_weight_constant {N : ℕ} (t : ℕ) (c : TwoBucketCandidate N) :
    twoBucketExponent t c = if twoBucketKey c then t else 0 := by
  cases c <;> rfl

theorem twoBucket_mass (N t : ℕ) : mass (twoBucketExponent (N := N) t) = (2:ℝ)^t + N := by
  simp [mass,weight,Fintype.sum_sum_type,twoBucketExponent]

theorem twoBucket_hitMass (N t : ℕ) :
    hitMass twoBucketHit (twoBucketExponent (N := N) t) () = (2:ℝ)^t := by
  simp [hitMass,weight,Fintype.sum_sum_type,twoBucketHit,twoBucketExponent]

theorem twoBucket_bump (N t : ℕ) :
    bump twoBucketHit (twoBucketExponent (N := N) t) () = twoBucketExponent (t+1) := by
  funext c
  rcases c with u | i
  · cases u
    simp [bump,twoBucketHit,twoBucketExponent]
  · simp [bump,twoBucketHit,twoBucketExponent]

theorem twoBucket_singleton_cover (N : ℕ) :
    Covers (twoBucketHit (N := N)) Set.univ {Sum.inl ()} := by
  intro _ _
  exact ⟨Sum.inl (),Finset.mem_singleton_self _,rfl⟩

theorem twoBucket_long_trace (T t : ℕ) (ht : t ≤ T) :
    LightTrace (twoBucketHit (N := 2^T)) Set.univ 1 t (twoBucketExponent t) := by
  induction t with
  | zero =>
    have he : twoBucketExponent (N := 2^T) 0 = fun _ => 0 := by
      funext c
      cases c <;> rfl
    rw [he]
    exact LightTrace.zero
  | succ t ih =>
    have prior := ih (by omega)
    have hpow : (2:ℝ)^t ≤ (2^T : ℕ) := by
      exact_mod_cast (Nat.pow_le_pow_right (by omega : 0 < 2) (show t ≤ T by omega))
    have light : (2*(1:ℝ))*hitMass twoBucketHit (twoBucketExponent (N := 2^T) t) () ≤
        mass (twoBucketExponent (N := 2^T) t) := by
      rw [twoBucket_mass,twoBucket_hitMass]
      nlinarith
    simpa only [twoBucket_bump] using LightTrace.step prior () (Set.mem_univ _) (by simpa using light)

theorem twoBucket_key_surjective (T : ℕ) :
    Function.Surjective (twoBucketKey (N := 2^T)) := by
  intro b
  cases b
  · exact ⟨Sum.inr ⟨0,Nat.two_pow_pos T⟩,rfl⟩
  · exact ⟨Sum.inl (),rfl⟩

/-- No universal light-trace cap follows from just a single covering candidate
and two buckets, even when every bucket has one constant weight exponent. -/
theorem two_buckets_no_uniform_trace_cap (cap : ℕ) :
    ∃ t : ℕ, cap < t ∧
      LightTrace (twoBucketHit (N := 2^t)) Set.univ 1 t (twoBucketExponent t) ∧
      Covers (twoBucketHit (N := 2^t)) Set.univ {Sum.inl ()} ∧
      Function.Surjective (twoBucketKey (N := 2^t)) := by
  exact ⟨cap+1,by omega,twoBucket_long_trace _ _ le_rfl,
    twoBucket_singleton_cover _,twoBucket_key_surjective _⟩

end SmallCover
