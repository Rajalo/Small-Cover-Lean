import SmallCover.PolyhedralTraces
import SmallCover.GlobalFromTrace

/-! The net and global logarithmic bounds with the spatial geometry discharged.
Finite candidate completeness and localization data remain explicit inputs. -/
noncomputable section
open scoped Classical BigOperators

namespace SmallCover

variable {J Candidate : Type*} [Fintype J] [DecidableEq J]
  [Fintype Candidate] [Nonempty Candidate]

theorem completePiece_net_exists
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P)
    (corner base : Candidate → Point3) (demand : Set Point3)
    (k : ℕ) (hk : 0 < k) (c : Candidate → ℕ) :
    ∃ S : Finset Candidate, S.card ≤ netSize 6912 (Fintype.card J) k ∧
      IsNet (fun a x => x ∈ completePiece P (corner a) (base a)) demand k c S :=
  net_exists_of_cubic_trace _ demand 6912 (Fintype.card J) k (by norm_num) hk
    (completePiece_cubicTraceBound f b P hP corner base demand) c

omit [Nonempty Candidate] in
theorem completePiece_weighted_net_failure_le_half
    (p : FiniteProbability.Distribution Candidate)
    (f : J → Point3 →L[ℝ] ℝ) (b : J → ℝ) (P : Set Point3)
    (hP : Cellwise (affineCell f b) P)
    (corner base : Candidate → Point3) (demand : Set Point3)
    (k : ℕ) (hk : 0 < k) :
    FiniteProbability.prob (FiniteProbability.iid p (Fin (netSize 6912 (Fintype.card J) k)))
      (BadSample p (fun a x => x ∈ completePiece P (corner a) (base a))
        demand (1 / (2 * (k : ℝ)))) ≤ 1 / 2 :=
  weighted_net_failure_le_half p _ demand 6912 (Fintype.card J) k (by norm_num) hk
    (completePiece_cubicTraceBound f b P hP corner base demand)

/-- The global theorem for an explicit sign-formula representation of P.
There is no trace-bound, cell-decomposition, or epsilon-net oracle hypothesis.
The finite candidates, local covers, and charging inequality are still inputs. -/
theorem global_logarithmic_cover_for_signRegion
    {Cell : Type*} [Fintype Cell] [DecidableEq Candidate]
    (f : J → Point3 →L[ℝ] ℝ) (offset : J → ℝ) (inside : (J → AffineSign) → Prop)
    (corner base : Candidate → Point3)
    (demand : Set Point3) (localDemand : Cell → Set Point3)
    (b opt : ℕ) (k : Cell → ℕ)
    (hk : ∀ d, 0 < k d) (hK : ∀ d, k d ≤ 32 * (Fintype.card J + 7) ^ 3)
    (hb : 0 < b) (hM : Fintype.card Candidate ≤ 2 ^ b)
    (O : Cell → Finset Candidate)
    (hcover : ∀ d, Covers
      (fun a x => x ∈ completePiece (signRegion f offset inside) (corner a) (base a))
      (localDemand d) (O d))
    (hsize : ∀ d, (O d).card ≤ k d)
    (hregions : ∀ x ∈ demand, ∃ d, x ∈ localDemand d)
    (hcharge : (∑ d, k d) ≤ 27 * opt) :
    ∃ S : Finset Candidate,
      Covers (fun a x => x ∈ completePiece (signRegion f offset inside) (corner a) (base a))
        demand S ∧
      (S.card : ℝ) ≤ 6939 *
        (Real.log 6913 + 4 * Real.log ((Fintype.card J : ℝ) + 2) + 19) * opt := by
  obtain ⟨S, hS, hcard⟩ := global_cover_from_trace
    (fun a x => x ∈ completePiece (signRegion f offset inside) (corner a) (base a))
    demand localDemand 6912 (Fintype.card J) (32 * (Fintype.card J + 7) ^ 3) b opt 27 k
    (by norm_num) hk hK hb hM O hcover hsize hregions hcharge
    (fun d => signRegion_cubicTraceBound f offset inside corner base (localDemand d))
  norm_num only [Nat.cast_ofNat, show (257 : ℝ)*27 = 6939 by norm_num] at hcard
  refine ⟨S, hS, hcard.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg opt)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 6939)
  have hlog := scaled_polynomial_budget_log 6912 (Fintype.card J)
  norm_num only [Nat.cast_ofNat] at hlog
  exact hlog

end SmallCover
