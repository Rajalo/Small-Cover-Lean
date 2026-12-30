import SmallCover.Draft.Gap
import SmallCover.Draft.Windows
import Mathlib.Analysis.Convex.Topology

/-! Lemma 10. The graph carried by straight tube axes has a continuous path inside the expanded cube. Connectedness alone is required of the subset. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Grid
abbrev Space := Pt 3
abbrev Cube (o : Space) (s : ℝ) := box o s
def enlarge (o : Space) (s r : ℝ) : Set Space :=
  {p | ∀ i, o i - r ≤ p i ∧ p i ≤ o i + s + r}
def near (r : ℝ) (x y : Space) := ∀ i, |x i-y i| ≤ r
theorem near_enlarge {o x y : Space} {s r : ℝ} (h : x ∈ Cube o s) (e : near r x y) :
    y ∈ enlarge o s r := by
  intro i
  have := abs_le.mp (e i)
  constructor <;> linarith [h i]

theorem enlarge_convex (o : Space) (s r : ℝ) : Convex ℝ (enlarge o s r) := by
  intro x hx y hy a b ha hb e i
  exact (convex_Icc (o i-r) (o i+s+r) (𝕜:=ℝ)) (hx i) (hy i) ha hb e

variable {I N : Type} [Fintype I] {r : ℝ}
/-- The contact conclusions of the tube construction. -/
structure Tubes (I N : Type) (r : ℝ) where
  pos : N → Space
  body : I → Set Space
  ends : I → N → Prop
  closed : ∀ i, IsClosed (body i)
  joint : ∀ i j x, x ∈ body i → x ∈ body j → i ≠ j →
    ∃ w, ends i w ∧ ends j w ∧ near r x (pos w)

def Tubes.graph (T : Tubes I N r) : Set Space :=
  {p | ∃ i u v, T.ends i u ∧ T.ends i v ∧ p ∈ segment ℝ (T.pos u) (T.pos v)}
def Tubes.inView (T : Tubes I N r) (o : Space) (s : ℝ) (i : I) (u : N) :=
  T.ends i u ∧ T.pos u ∈ enlarge o s r

variable {K : Set Space} {o : Space} {s : ℝ}
omit [Fintype I] in
theorem Tubes.visible_contact (T : Tubes I N r) (b : K ⊆ Cube o s) :
    ∀ i j x, x ∈ K → x ∈ T.body i → x ∈ T.body j → i ≠ j →
      ∃ w, T.inView o s i w ∧ T.inView o s j w := by
  intro i j x hx h₁ h₂ ne
  obtain ⟨w,e,f,h⟩ := T.joint i j x h₁ h₂ ne
  exact ⟨w,⟨e,near_enlarge (b hx) h⟩,f,near_enlarge (b hx) h⟩

theorem geometric_trace (T : Tubes I N r) (hr : 0 ≤ r)
    (conn : IsPreconnected K) (b : K ⊆ Cube o s) (sub : K ⊆ ⋃ i, T.body i)
    {i j : I} {u v : N} (eu : T.ends i u) (ev : T.ends j v)
    (hu : T.pos u ∈ K ∩ T.body i) (hv : T.pos v ∈ K ∩ T.body j) :
    JoinedIn (T.graph ∩ enlarge o s r) (T.pos u) (T.pos v) := by
  have aux (x : Space) (hx : x ∈ K) : x ∈ enlarge o s r :=
    near_enlarge (b hx) (fun _ => by simpa using hr)
  have path := trace conn T.body T.closed sub _ (T.visible_contact b) ⟨_,hu⟩ ⟨_,hv⟩
    (show T.inView o s i u from ⟨eu,aux _ hu.1⟩) (show T.inView o s j v from ⟨ev,aux _ hv.1⟩)
  clear ev hv
  induction path with
  | refl =>
    exact JoinedIn.refl ⟨⟨i,u,u,eu,eu,left_mem_segment ℝ _ _⟩,aux _ hu.1⟩
  | @tail a d _ h ih =>
    obtain ⟨e,h₁,h₂⟩ := h
    apply ih.trans
    apply JoinedIn.of_segment_subset
    exact fun p hp => ⟨⟨e,a,d,h₁.1,h₂.1,hp⟩,(enlarge_convex _ _ _).segment_subset h₁.2 h₂.2 hp⟩

end SmallCover.Draft.Stars
