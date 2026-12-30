import SmallCover.Draft.SlitSeparation

/-! Near a first hit the old material agrees with one complete
vertical bar. Removing the closed channel and taking closure agrees
locally with leaving the two smaller closed rectangles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

def Near (p : Plane) (P Q : Set Plane) := ∀ᶠ q in 𝓝 p, q ∈ P ↔ q ∈ Q
variable {p : Plane} {P Q R S : Set Plane}

theorem Near.tr (a : Near p P Q) (b : Near p Q R) : Near p P R := by
  filter_upwards [a,b] with _ x y using x.trans y

theorem Near.atPoint (a : Near p P Q) : p ∈ P ↔ p ∈ Q := a.self_of_nhds

theorem Near.inner (a : Near p P Q) : p ∈ interior P ↔ p ∈ interior Q := by
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  exact ⟨fun hp => (a.and hp).mono fun _ h => h.1.mp h.2,
    fun hq => (a.and hq).mono fun _ h => h.1.mpr h.2⟩

theorem Near.cl (a : Near p P Q) : p ∈ closure P ↔ p ∈ closure Q := by
  rw [mem_closure_iff_frequently,mem_closure_iff_frequently]
  exact ⟨fun hp => (hp.and_eventually a).mono fun _ h => h.2.mp h.1,
    fun hq => (hq.and_eventually a).mono fun _ h => h.2.mpr h.1⟩

theorem Near.rim (a : Near p P Q) : p ∈ frontier P ↔ p ∈ frontier Q := by
  simp only [frontier,mem_diff,a.inner,a.cl]

theorem Near.again (a : Near p P Q) : ∀ᶠ q in 𝓝 p, Near q P Q :=
  eventually_eventually_nhds.mpr a

theorem Near.cut_eq (a : Near p P Q) (b : Near p R S) : Near p (cut P R) (cut Q S) := by
  have g : Near p (interior P ∩ Rᶜ) (interior Q ∩ Sᶜ) := by
    filter_upwards [a.again,b] with q x y using and_congr x.inner (not_congr y)
  exact g.again.mono fun _ h => h.cl

theorem off_slits (reg : closure (interior P) = P) (cl : IsClosed R) (miss : p ∉ R) :
    Near p (cut P R) P := by
  have a : Near p P P := Eventually.of_forall fun _ => Iff.rfl
  have b : Near p R ∅ := by
    filter_upwards [cl.isOpen_compl.mem_nhds miss] with q h using iff_false_intro h
  simpa only [cut,compl_empty,inter_univ,reg] using a.cut_eq b

variable {l r b t u v : ℝ}

theorem split_plate (a : l < u) (c : u < v) (d : v < r) (h : b < t) :
    cut (plate l r b t) (plate u v b t) = plate l u b t ∪ plate v r b t := by
  have e : interior (plate l r b t) ∩ (plate u v b t)ᶜ =
      (Ioo l u ×ˢ Ioo b t) ∪ (Ioo v r ×ˢ Ioo b t) := by
    ext p
    simp only [mem_inter_iff,plate_open,mem_compl_iff,plate_mem,mem_union,mem_prod,mem_Ioo]
    constructor
    · rintro ⟨⟨⟨x,y⟩,z,w⟩,no⟩
      rcases lt_or_ge p.1 u with q|q
      · exact .inl ⟨⟨x,q⟩,z,w⟩
      exact .inr ⟨⟨lt_of_not_ge (fun bad => no ⟨⟨q,bad⟩,z.le,w.le⟩),y⟩,z,w⟩
    · rintro (⟨⟨x,y⟩,z,w⟩|⟨⟨x,y⟩,z,w⟩)
      · exact ⟨⟨⟨x,y.trans (c.trans d)⟩,z,w⟩,fun g => not_le_of_gt y g.1.1⟩
      · exact ⟨⟨⟨(a.trans c).trans x,y⟩,z,w⟩,fun g => not_le_of_gt x g.1.2⟩
  rw [cut,e,closure_union,rectangle_closure a h,rectangle_closure d h]
  rfl

theorem at_left (x : p.1 < v) : Near p (plate l u b t ∪ plate v r b t) (plate l u b t) := by
  filter_upwards [(continuous_fst.tendsto p).eventually (Iio_mem_nhds x)] with q h
  exact ⟨fun z => z.resolve_right (fun w => not_le_of_gt h w.1.1),fun z => .inl z⟩

theorem at_right (x : u < p.1) : Near p (plate l u b t ∪ plate v r b t) (plate v r b t) := by
  filter_upwards [(continuous_fst.tendsto p).eventually (Ioi_mem_nhds x)] with q h
  exact ⟨fun z => z.resolve_left (fun w => not_le_of_gt h w.1.2),fun z => .inr z⟩

end SmallCover.Draft.Mesh.Surgery
