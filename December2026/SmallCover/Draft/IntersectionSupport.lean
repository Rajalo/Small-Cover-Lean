import SmallCover.Draft.IsolatedSupport

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2200000

open Set Grid Events Exchange Density Relation

open Metric

/-- The genus-zero specialization of Raman–Singh, Theorems 14 and 9,
with the straight-line drawing form of planarity. Each family has
its own weak non-piercing hypothesis. No condition between the two
families, or involving a chosen subfamily, is used. -/
def IntersectionSupport :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (A : I → Set XY) (B : J → Set XY),
    Weak I A → Weak J B →
    ∃ G : I → I → Prop, Nonempty (Lines G) ∧
      ∀ j i k, (A i ∩ B j).Nonempty → (A k ∩ B j).Nonempty →
        ReflTransGen (fun u v => G u v ∧ (A v ∩ B j).Nonempty) i k

theorem convex_loops {R : Set XY} (h : Convex ℝ R) : contracts R := by
  intro γ c m e
  have z : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  let H := fun x : ℝ × ℝ => (1-x.2) • γ x.1 + x.2 • γ 0
  refine ⟨H,?_,?_,?_,?_⟩
  · exact ((continuousOn_const.sub continuousOn_snd).smul
      (c.comp continuousOn_fst (fun _ a => a.1))).add
      (continuousOn_snd.smul continuousOn_const)
  · intro x a
    exact h (m a.1) (m z) (sub_nonneg.mpr a.2.2) a.2.1 (by ring)
  · intro t _
    simp [H]
  · intro s _
    simp only [H,← e,← add_smul,sub_add_cancel,one_smul,and_self]

theorem query_region (x : XY) {r : ℝ} (p : 0 < r) : SimpleRegion (closedBall x r) :=
  ⟨isCompact_closedBall _ _,(convex_closedBall x r).isPathConnected
    ⟨x,mem_closedBall_self p.le⟩,convex_loops (convex_closedBall _ _)⟩

theorem separate_family {J : Type} (B : J → Set XY) (a : ∀ j, SimpleRegion (B j))
    (d : ∀ i j, i ≠ j → Disjoint (B i) (B j)) : Weak J B := by
  refine ⟨?_,a,?_⟩
  · intro i j e
    by_contra n
    obtain ⟨x,m⟩ := (a i).paths.isConnected.nonempty
    exact disjoint_left.mp (d i j n) m (e ▸ m)
  intro i j n
  have f : B i \ B j = B i := Subset.antisymm diff_subset
    (fun _ m => ⟨m,disjoint_left.mp (d i j n) m⟩)
  rw [f]
  exact Or.inl (a i).paths.isConnected

theorem select_weak {I : Type} {R : I → Set XY} (h : Weak I R) (T : Finset I) :
    Weak (↥T) (fun i => R i) :=
  ⟨h.1.comp Subtype.val_injective,fun i => h.2.1 i,
    fun _ _ n => h.2.2 _ _ (fun e => n (Subtype.ext e))⟩

/-- The incidence theorem now receives two actual finite families.
The auxiliary squares may contain boundary witnesses. -/
theorem to_square_support (prior : IntersectionSupport) : SquareSupport := by
  intro C _ _ R w T Y fin r p d
  letI := fin.fintype
  let B : ↥Y → Set XY := fun y => closedBall y.val (r y.val)
  have z : Weak (↥Y) B :=
    separate_family B (fun y => query_region _ (p _ y.property))
      (fun i j n => d _ i.property _ j.property (fun e => n (Subtype.ext e)))
  obtain ⟨G,⟨L⟩,q⟩ := prior _ B (select_weak w T) z
  refine ⟨extendGraph T G,⟨extended L⟩,?_⟩
  intro y hy u hu a v hv b
  exact lift_route (P:=fun t => (R t ∩ closedBall y (r y)).Nonempty)
    (q ⟨y,hy⟩ ⟨u,hu⟩ ⟨v,hv⟩ a b)

end SmallCover.Draft.Scheme.Citations

