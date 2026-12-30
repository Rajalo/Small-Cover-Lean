import SmallCover.Draft.HardOracle

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Hardness
set_option maxHeartbeats 2200000

open Set Bars Gadgets
variable {P Q : Set Plane} {k m : ℕ}

open Scheme Ray

/-- W[1]-hardness via the concrete reduction from Clique. The same
exponent works for preprocessing, output size and the numeric budget.
Clique completeness and the machine interpretation are external. -/
def reducesClique (s : Mode) (t : Task) : Prop :=
  ∃ d : ℕ, ∀ G : Source,
    let z := target s G
    let n := (G.size+2)^d
    localOps s G ≤ n ∧ small z.1 n ∧ z.2 ≤ n ∧
    validInput s z.1 ∧ 0 < z.2 ∧ z.2 ≤ (120*(G.want+2)+41)^2 ∧
    (yes s t (Rim.decode z.1) z.2 ↔ G.hit)

theorem many_one {s : Mode} {t : Task} (prior : needsPrior s t) : reducesClique s t := by
  obtain ⟨d,h⟩ := ((charged s).add volume).add count_cap
  refine ⟨d,fun G => ?_⟩
  intro z n
  have w : localOps s G + capacity G + z.2 ≤ n := h G
  exact ⟨by omega,(record_size s G).mono (by omega),by omega,transfer s t prior G⟩

/-- A program solving an exact-side approximation problem would give
the displayed, single uniform FPT program for arbitrary Clique inputs. -/
def excludesScheme (s : Mode) (t : Task) :=
  ∀ D : Oracle ℕ, approximates s t D → uniformTime s D → testsClique (approximateClique s D)

structure Conclusion (s : Mode) (t : Task) : Prop where
  map : reducesClique s t
  search : ∀ D : Oracle Bool, decides s t D → uniformTime s D → testsClique (decideClique s D)
  exact_side : excludesScheme s t

theorem consequence {s : Mode} {t : Task} (p : needsPrior s t) : Conclusion s t :=
  ⟨many_one p,fun _ => decision_client p,fun _ => eptas_client p⟩

/-- Section 5, Theorem 20 for covers. No partition input. -/
theorem connected_cover : Conclusion .connected .cover := consequence (by intro _ h; cases h)

/-- The only use of Aamand et al., Theorem 10 in this reduction. -/
theorem connected_partition (prior : CoverToPartition) : Conclusion .connected .partition :=
  consequence (fun _ _ => prior)

theorem section_five (prior : CoverToPartition) :
    Conclusion .connected .cover ∧ Conclusion .connected .partition :=
  ⟨connected_cover,connected_partition prior⟩

/-- Section 6, Theorem 27 and both disconnected variants of the
corollary. Both outputs have exactly one boundary list. -/
theorem section_six : Conclusion .disco .cover ∧ Conclusion .disco .partition :=
  ⟨consequence (by intro h;cases h),consequence (by intro h;cases h)⟩

/-- Corollary 30 for the two problems named in the paper. -/
theorem corollary_thirty : excludesScheme .connected .cover ∧ excludesScheme .disco .cover :=
  ⟨connected_cover.exact_side,section_six.1.exact_side⟩

end SmallCover.Draft.Mesh.Hardness
