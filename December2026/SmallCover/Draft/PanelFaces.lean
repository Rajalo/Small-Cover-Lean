import SmallCover.Draft.PanelAtoms

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

namespace View
variable (V : View J)

/-- One overlay for a neighboring pair. The key contains both sets
of cut coordinates so no compatibility of triangulations is required. -/
abbrev pair (a c : Coord) := (V.voxel a).voxel c
def seam (a c : Coord) (σ : Plus J → AffineSign) :=
  ∃ t, ((a t + 1 = c t ∧ σ (.inr (t,true)) = .zero) ∨
         (c t + 1 = a t ∧ σ (.inr (t,false)) = .zero)) ∧
    ∀ j, j ≠ t → a j = c j ∧ σ (.inr (j,false)) = .positive ∧ σ (.inr (j,true)) = .negative

omit [Fintype J] in
theorem seam_iff (x : Space) :
    seam a c (key (V.voxel a).tab.D x) ↔ across a c x := by
  unfold seam across
  apply exists_congr
  intro i
  have l (j : Fin 3) : key (V.voxel a).tab.D x (.inr (j,false)) = affineSign (x j - a j) :=
    V.side _ _ _ _ _ _
  have r (j : Fin 3) : key (V.voxel a).tab.D x (.inr (j,true)) = affineSign (x j - (a j + (1:ℝ))) := by
    simp [voxel,cut,side]
  simp only [l,r,← AffineSign.holds_iff,AffineSign.holds,sub_eq_zero,sub_pos,sub_neg]
  refine and_congr (or_congr (and_congr_right fun w => ?_) Iff.rfl) Iff.rfl
  rw [← w,Int.cast_add,Int.cast_one]

def contact (i j : V.Vertex) (σ : Plus (Plus J) → AffineSign) :=
  let l := σ ∘ Sum.inl
  let r := Sum.elim (l ∘ Sum.inl) (σ ∘ Sum.inr)
  seam i.1 j.1 l ∧ V.ok (l ∘ Sum.inl) = true ∧
    (V.voxel i.1).wall i.2 l = true ∧ (V.voxel j.1).wall j.2 r = true

def linked (i j : V.Vertex) :=
  let W := V.pair i.1 j.1
  ∃ q : W.Node, V.contact i j (W.tab.signs q)

variable {V}
theorem describes.contact (h : V.describes U) (i j : V.Vertex) (x : Space) :
    V.contact i j (key (V.pair i.1 j.1).tab.D x) ↔
    across i.1 j.1 x ∧ x ∈ U ∧ x ∈ closure (V.patch i) ∧ x ∈ closure (V.patch j) := by
  have w : Sum.elim (key V.tab.D x) (key (V.pair i.1 j.1).tab.D x ∘ Sum.inr) =
      key (V.voxel j.1).tab.D x := by
    funext t; cases t <;> rfl
  change seam i.1 j.1 (key (V.voxel i.1).tab.D x) ∧ V.ok (key V.tab.D x) = true ∧
    (V.voxel i.1).wall i.2 (key (V.voxel i.1).tab.D x) = true ∧
    (V.voxel j.1).wall j.2 (Sum.elim (key V.tab.D x) (key (V.pair i.1 j.1).tab.D x ∘ Sum.inr)) = true ↔ _
  rw [w]
  exact and_congr (V.seam_iff x) (and_congr (h x)
    (and_congr ((h.cut 0 i.1).closed i.2 x) ((h.cut 0 j.1).closed j.2 x)))

theorem describes.links (h : V.describes U) (op : IsOpen U) (i j : V.Vertex) :
    V.linked i j ↔ faceEdge U V.address V.patch i j := by
  let W := V.pair i.1 j.1
  constructor
  · rintro ⟨q,m⟩
    have e := W.tab.entry.mp (W.tab.own q)
    have g : V.contact i j (key W.tab.D (W.tab.point q)) := e.symm ▸ m
    obtain ⟨p,u,a,c⟩ := (h.contact i j _).mp g
    obtain ⟨r,b,s⟩ := Metric.isOpen_iff.mp op _ u
    exact ⟨_,p,a,c,r,b,s,h.atoms.fill a b s,h.atoms.fill c b s⟩
  rintro ⟨x,p,a,c,r,b,s,_,_⟩
  obtain ⟨q,m⟩ := W.tab.pick x
  have t := (h.contact i j x).mpr ⟨p,s (Metric.mem_ball_self b),a,c⟩
  exact ⟨q,(W.tab.entry.mp m) ▸ t⟩

end View
end SmallCover.Draft.Panels
