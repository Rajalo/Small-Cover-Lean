import SmallCover.Draft.FirstHit

/-! Recover a starting bar from a marked edge. The hole is bounded
with its highest boundary at height b. If a bar through the midpoint
extended below b, it would contain nearby points of the hole. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {P H : Set Plane} {a b : ℤ} {F : Set Bar}

theorem height_bounded (compact : IsCompact (closure H)) {u : ℝ}
    (high : ∀ z ∈ frontier H, z.2 ≤ u) (p : Plane) (hp : p ∈ H) : p.2 ≤ u := by
  obtain ⟨q,hq,m⟩ := compact.exists_isMaxOn ⟨p,subset_closure hp⟩ continuous_snd.continuousOn
  have top : q ∈ frontier H := by
    refine ⟨hq,?_⟩
    intro inside
    obtain ⟨r,hr,g⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
    have close : (q.1,q.2+r/2) ∈ Metric.ball q r := by
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff,abs_lt,abs_lt]
      exact ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,by dsimp; linarith,by dsimp; linarith⟩
    have bad : q.2+r/2 ≤ q.2 := m (subset_closure (g close))
    linarith
  exact (show p.2 ≤ q.2 from m (subset_closure hp)).trans (high _ top)

theorem roof_bar (sub : Vertical F) (hole : Disjoint H (unionOf F))
    (bounded : IsCompact (closure H)) (high : ∀ p ∈ frontier H, p.2 ≤ (b:ℝ))
    (rim : frontier H ⊆ frontier (unionOf F))
    (mid : ((a:ℝ)+1/2,(b:ℝ)) ∈ frontier H) :
    ∃ z ∈ F, z.col = a ∧ z.bot = b := by
  let p : Plane := ((a:ℝ)+1/2,(b:ℝ))
  have closed : IsClosed (unionOf F) := sub.fin.isClosed_biUnion (fun _ _ => plate_closed)
  have pm : p ∈ unionOf F := closed.closure_eq.subset (rim mid).1
  obtain ⟨z,hz,g⟩ := mem_iUnion₂.mp pm
  have eq : z.col = a := by
    have l : z.col < a+1 := by
      have : (z.col:ℝ) ≤ a+(1:ℝ)/2 := g.1.1
      exact_mod_cast (show (z.col:ℝ) < a+(1:ℝ) by linarith)
    have r : a < z.col+1 := by
      have : (a:ℝ)+1/2 ≤ z.col+(1:ℝ) := g.1.2
      exact_mod_cast (show (a:ℝ) < z.col+(1:ℝ) by linarith)
    omega
  refine ⟨z,hz,eq,?_⟩
  have l : z.bot ≤ b := Int.cast_le.mp g.2.1
  by_contra ne
  have bot : (z.bot:ℝ) < p.2 := Int.cast_lt.mpr (lt_of_le_of_ne l ne)
  have x : p.1 ∈ Ioo (z.col:ℝ) ((z.col:ℝ)+1) := by
    rw [eq]; dsimp [p]; constructor <;> linarith
  have nbr : ∀ᶠ q in 𝓝 p, q ∈ Ioo (z.col:ℝ) ((z.col:ℝ)+1) ×ˢ Ioi (z.bot:ℝ) :=
    (isOpen_Ioo.prod isOpen_Ioi).mem_nhds ⟨x,bot⟩
  obtain ⟨q,hq,t⟩ := ((mem_closure_iff_frequently.mp (show p ∈ closure H from mid.1)).and_eventually nbr).exists
  have u : q.2 ≤ z.top := (height_bounded bounded high q hq).trans g.2.2
  exact disjoint_left.mp hole hq (mem_iUnion₂.mpr ⟨z,hz,⟨t.1.1.le,t.1.2.le⟩,t.2.le,u⟩)

end SmallCover.Draft.Mesh.Surgery
