import SmallCover.Draft.BoxCuts

/-! Obtain integer projection intervals by scanning the vertices of the positive shells. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Set Grid Stars
theorem blend_range {x y : Space} {d : Fin 3} {a b t : ℝ} (hx : x d ∈ Icc a b)
    (hy : y d ∈ Icc a b) (h : t ∈ Icc (0:ℝ) 1) : blend x y t d ∈ Icc a b := by
  have p := sub_nonneg.mpr h.2
  unfold blend
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 p,mul_le_mul_of_nonneg_left hy.1 h.1],
    by nlinarith [mul_le_mul_of_nonneg_left hx.2 p,mul_le_mul_of_nonneg_left hy.2 h.1]⟩

namespace Surface
variable (D : Surface) (d : Fin 3) (s : D.Id)
def lowEnd := (D.panels s).verts.inf' (D.panels s).ne fun x => x d
def highEnd := (D.panels s).verts.sup' (D.panels s).ne fun x => x d
theorem ends (z) (m : z ∈ frontier (D.C.inn s)) : z d ∈ Icc (D.lowEnd d s) (D.highEnd d s) := by
  have g (x) (h : x ∈ (D.panels s).verts) : x d ∈ Icc (D.lowEnd d s) (D.highEnd d s) :=
    ⟨Finset.inf'_le (fun x => x d) h,Finset.le_sup' (fun x => x d) h⟩
  obtain ⟨a,ha,b,hb,c,hc,t,ht,u,hu,rfl⟩ := (D.panels s).filled _ m
  exact blend_range (g _ ha) (blend_range (g _ hb) (g _ hc) ht) hu

theorem project_part : D.lowEnd d s < D.highEnd d s ∧
    (fun z : Space => z d) '' D.part s = Ioo (D.lowEnd d s) (D.highEnd d s) := by
  obtain ⟨x,hx,y,hy,l,e⟩ := D.C.outer_projection (D.co s) d
  have g : (D.C.inner s).val ⊆ (fun z : Space => z d) ⁻¹' Icc (x d) (y d) := by
    intro z m
    exact Ioo_subset_Icc_self (e.subset ⟨z,m,rfl⟩)
  have w (z) (h : z ∈ (D.panels s).verts) : z d ∈ Icc (x d) (y d) :=
    closure_minimal g (isClosed_Icc.preimage (continuous_apply _))
      (D.C.rim_limits ((D.panels s).onSurface _ h))
  have a : D.lowEnd d s = x d := (D.ends d s _ hx).1.antisymm
    (Finset.le_inf' _ _ (fun z h => (w _ h).1))
  have b : D.highEnd d s = y d :=
    (Finset.sup'_le _ _ (fun z h => (w _ h).2)).antisymm (D.ends d s _ hy).2
  rw [a,b]
  exact ⟨l,e⟩

def intervals (b : ℕ) := (Finset.univ.filter D.plus).image fun i =>
  (⌊D.lowEnd d i/(b:ℝ)⌋,⌈D.highEnd d i/(b:ℝ)⌉)

theorem intervals_size (b : ℕ) : (D.intervals d b).card ≤ 5*D.n := by
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  simpa [Id] using D.face_bound

theorem intervals_spec {b : ℕ} (hb : 0 < b) (k : ℤ) :
    (slice D.material b d k).Nonempty ↔ ∃ t ∈ D.intervals d b, t.1 ≤ k ∧ k < t.2 := by
  have g (i : D.Id) := slice_range hb (D.project_part d i).1 (D.project_part d i).2 k
  constructor
  · rintro ⟨x,hx,a⟩
    obtain ⟨i,hi,e⟩ := D.parts.surjOn
      (show connectedComponentIn D.material x ∈ rooms D.material from ⟨x,hx,rfl⟩)
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩),
      Finset.mem_Ico.mp ((g i).mp ⟨x,e.symm.subset (mem_connectedComponentIn hx),a⟩)⟩
  rintro ⟨t,m,h⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨x,hx,a⟩ := (g i).mpr (Finset.mem_Ico.mpr h)
  exact ⟨x,(room_info D.op ⟨_,D.parts.mapsTo (Finset.mem_filter.mp hi).2⟩).2.2 hx,a⟩
end Surface

end SmallCover.Draft.Clip
