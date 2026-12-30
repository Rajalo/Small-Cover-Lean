import SmallCover.Draft.CrossingBall

/-! The only assumptions on an intersected facet are that no other facet passes through that point and the supporting equation varies along the ray. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {P : Set E} {A : Fin n → Set E} {L : ℝ → E}

def transverse (L : ℝ → E) (A : Fin n → Set E) :=
  ∀ i v, L v ∈ A i → ∃ (f : E →L[ℝ] ℝ) (c : ℝ), c ≠ 0 ∧
    (∀ z ∈ A i, f z = f (L v)) ∧ ∀ y, f (L y) - f (L v) = c*(y-v)

theorem parity_rule (reg : closure (interior P) = P)
    (co : IsCompact P) (mesh : ∀ x, x ∈ frontier P ↔ ∃ i, x ∈ A i)
    (closed : ∀ i, IsClosed (A i)) (cl : Continuous L)
    (height : E → ℝ) (cont : Continuous height) (read : ∀ t, height (L t) = t)
    (single : ∀ i j v, L v ∈ A i → L v ∈ A j → j = i)
    (flat : transverse L A) (a : ℝ) (off : L a ∉ frontier P) :
    (ahead L A a).card % 2 = 1 ↔ L a ∈ interior P := by
  have unq (i) (u v) (m : L u ∈ A i) (k : L v ∈ A i) : u = v := by
    obtain ⟨f,c,h,g,s⟩ := flat _ _ k
    exact sub_eq_zero.mp ((mul_eq_zero.mp ((s u).symm.trans (sub_eq_zero.mpr (g _ m)))).resolve_left h)
  have switch : switches P L A := by
    intro i v m b bv
    let S := ⋃ j ∈ Finset.univ.erase i, A j
    have cS : IsClosed S := isClosed_biUnion_finset fun j _ => closed j
    have out : L v ∈ Sᶜ := by
      intro e
      obtain ⟨j,hj,k⟩ := mem_iUnion₂.mp e
      exact (Finset.mem_erase.mp hj).1 (single i j v m k)
    obtain ⟨r,hr,small⟩ := Metric.isOpen_iff.mp cS.isOpen_compl _ out
    have unique (z) (w : z ∈ Metric.ball (L v) r) (j) (g : z ∈ A j) : j = i := by
      by_contra bad
      exact small w (mem_iUnion₂.mpr ⟨j,Finset.mem_erase.mpr ⟨bad,Finset.mem_univ _⟩,g⟩)
    obtain ⟨f,c,nz,g,s⟩ := flat i v m
    have wall (z) (w : z ∈ Metric.ball (L v) r) (hit : z ∈ frontier P) : f z = f (L v) := by
      obtain ⟨j,h⟩ := (mesh _).mp hit
      exact g z ((unique z w j h) ▸ h)
    obtain ⟨e,he,sub⟩ := Metric.continuous_iff.mp cl v r hr
    let d := min (e/2) ((v-b)/2)
    have hd : 0 < d := lt_min (by positivity) (by linarith)
    have l : b < v-d := by linarith [min_le_right (e/2) ((v-b)/2)]
    have ne (z) (lo : v-d ≤ z) (hi : z ≤ v+d) : L z ∈ Metric.ball (L v) r := by
      apply sub
      rw [Real.dist_eq,abs_lt]
      have : d ≤ e/2 := min_le_left _ _
      constructor <;> linarith
    refine ⟨v-d,v+d,l,by linarith,by linarith,?_,?_⟩
    · have x := (mesh _).mpr ⟨i,m⟩
      have p := ne (v-d) le_rfl (by linarith)
      have q := ne (v+d) (by linarith) le_rfl
      rcases lt_or_gt_of_ne nz with h|h
      · have o := flip_at reg x hr wall q p (by nlinarith [s (v+d)]) (by nlinarith [s (v-d)])
        exact ⟨fun l' r' => (o.mp r') l',fun r' => Classical.byContradiction fun z => r' (o.mpr z)⟩
      exact flip_at reg x hr wall p q (by nlinarith [s (v-d)]) (by nlinarith [s (v+d)])
    intro j y lo hi w
    have eq := unique _ (ne y (by linarith) hi) j w
    exact ⟨eq,unq i y v (eq ▸ w) m⟩
  refine parity_of_switches cl mesh ?_ unq switch a off
  intro b
  obtain ⟨t,ht⟩ := (co.image cont).bddAbove
  refine ⟨max b (t+1),le_max_left _ _,?_⟩
  intro hit
  have hi := ht (mem_image_of_mem height hit)
  rw [read] at hi
  linarith [le_max_right b (t+1)]

end SmallCover.Draft.Ray
