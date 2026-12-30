import SmallCover.Draft.ShellStream
import SmallCover.Draft.PatchIncidence
import SmallCover.Draft.RecordCost

/-! Canonical component keys independent of clipping order and of triangulation. A lexicographic minimum on the outer shell is the minimum on the closure of the represented material component. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Stars Grid Set
abbrev Key := ℝ ×ₗ ℝ ×ₗ ℝ
def coordKey (x : Space) : Key := toLex (x 0,toLex (x 1,x 2))
theorem coord_inj : Function.Injective coordKey := by
  intro x y g
  have h := toLex.injective g
  have r := toLex.injective (congrArg Prod.snd h)
  funext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.fst r
  exact congrArg Prod.snd r

def blend (x y : Space) (t : ℝ) := fun i => (1-t)*x i+t*y i
theorem blend_le {x y : Space} (h : coordKey x ≤ coordKey y) {t : ℝ} (p : 0 ≤ t) :
    coordKey x ≤ coordKey (blend x y t) := by
  rcases p.eq_or_lt with a|a
  · subst t; rw [show blend x y 0 = x by funext i; simp [blend]]
  simp only [coordKey,Prod.Lex.le_iff,ofLex_toLex] at h ⊢
  rcases h with g|⟨g,r|⟨r,k⟩⟩
  · left; unfold blend; nlinarith
  · right; unfold blend; exact ⟨by rw [g]; ring,Or.inl (by nlinarith)⟩
  right; unfold blend
  exact ⟨by rw [g]; ring,Or.inr ⟨by rw [r]; ring,by nlinarith⟩⟩

theorem blend_min {x y : Space} {v : Key} (hx : v ≤ coordKey x) (hy : v ≤ coordKey y)
    {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : v ≤ coordKey (blend x y t) := by
  rcases le_total (coordKey x) (coordKey y) with e|e
  · exact hx.trans (blend_le e h.1)
  have z : blend x y t = blend y x (1-t) := by funext i; unfold blend; ring
  rw [z]
  exact hy.trans (blend_le e (sub_nonneg.mpr h.2))

structure Panels (R : Set Space) where
  verts : Finset Space
  ne : verts.Nonempty
  onSurface : ∀ x ∈ verts, x ∈ R
  filled : ∀ x ∈ R, ∃ a ∈ verts, ∃ b ∈ verts, ∃ c ∈ verts,
    ∃ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, x = blend a (blend b c t) u

def first {R : Set Space} (D : Panels R) := D.verts.inf' D.ne coordKey
theorem panel_min {R : Set Space} (D : Panels R) :
    first D ∈ coordKey '' R ∧ ∀ x ∈ R, first D ≤ coordKey x := by
  obtain ⟨x,hx,e⟩ := Finset.exists_mem_eq_inf' D.ne coordKey
  have g (y) (h : y ∈ D.verts) : first D ≤ coordKey y := Finset.inf'_le _ h
  refine ⟨⟨x,D.onSurface _ hx,e.symm⟩,?_⟩
  intro y hy
  obtain ⟨a,ha,b,hb,c,hc,_,t,_,u,rfl⟩ := D.filled _ hy
  exact blend_min (g a ha) (blend_min (g b hb) (g c hc) t) u

def Minimum (U : Set Space) (v : Key) :=
  v ∈ coordKey '' closure U ∧ ∀ x ∈ closure U, v ≤ coordKey x

theorem min_unique {U : Set Space} {v w} (a : Minimum U v) (b : Minimum U w) : v = w := by
  obtain ⟨x,hx,rfl⟩ := a.1
  obtain ⟨y,hy,rfl⟩ := b.1
  exact (a.2 _ hy).antisymm (b.2 _ hx)

namespace Collars
variable {S : Type} [Finite S] (F : Collars S)
theorem first_min (s : S) (D : Panels (frontier (F.inn s))) (co : IsCompact (closure (F.inn s))) :
    Minimum (F.inner s).val (first D) := by
  refine ⟨image_mono (F.rim_limits (s:=s)) (panel_min D).1,fun x hx => ?_⟩
  have h : x ∈ closure (F.inn s) := closure_mono (F.diagram.yes s) hx
  by_cases a : x ∈ F.inn s
  · obtain ⟨y,hy,_,_,g,_⟩ := frontier_ends (F.inside s) co ⟨x,a⟩ 0
    exact (panel_min D).2 _ hy |>.trans (Prod.Lex.le_iff.mpr (Or.inl (g x a).1))
  exact (panel_min D).2 _ ⟨h,fun u => a (interior_subset u)⟩

omit [Finite S] in
theorem first_inj (D : ∀ s, Panels (frontier (F.inn s))) :
    Function.Injective (fun s => first (D s)) := by
  intro s t g
  obtain ⟨x,hx,r⟩ := (panel_min (D s)).1
  obtain ⟨y,hy,e⟩ := (panel_min (D t)).1
  have eq := coord_inj ((r.trans g).trans e.symm)
  subst y
  exact Classical.byContradiction fun n => disjoint_left.mp (F.separate s t n) (F.rim_band hx) (F.rim_band hy)
end Collars

end SmallCover.Draft.Clip
