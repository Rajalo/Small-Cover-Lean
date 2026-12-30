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

def hull (g : V.Part) := Finset.univ.filter fun i : V.Node => V.wall g (V.tab.signs i) = true
theorem nonempty (g : V.Part) : (V.hull g).Nonempty := by
  obtain ⟨i,p,rfl⟩ := V.token_exists g
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [wall,decide_eq_true_eq]
  exact ⟨i,finiteReach_start _ _ _,fun _ => Or.inr rfl⟩

def lowEnd (g : V.Part) (d : Fin 3) := (V.hull g).inf' (V.nonempty g) fun i => V.tab.point i d
def highEnd (g : V.Part) (d : Fin 3) := (V.hull g).sup' (V.nonempty g) fun i => V.tab.point i d

variable {V}
theorem describes.members (h : V.describes U) (g : V.Part) (i) :
    i ∈ V.hull g ↔ V.tab.point i ∈ closure (V.shape g) := by
  rw [hull,Finset.mem_filter,← h.closed g, V.tab.entry.mp (V.tab.own i)]
  exact and_iff_right (Finset.mem_univ _)

/-- Beyond any extremum there is still a short segment of its own
sign class, unless the sample has the same extreme coordinate. -/
theorem describes.extend (h : V.describes U) (g : V.Part)
    {x : Space} (hx : x ∈ closure (V.shape g)) :
    ∃ i ∈ V.hull g, ∃ t : ℝ, 1 < t ∧ ray (V.tab.point i) x t ∈ closure (V.shape g) := by
  obtain ⟨i,k⟩ := V.tab.pick x
  have u := inside.mp k
  have l : V.tab.point i ∈ closure (V.shape g) := ((h.closed g).signs x _ u).mp hx
  have op := stays u
  have m : (1:ℝ) ∈ (ray (V.tab.point i) x) ⁻¹' V.tab.region i := by
    simpa [ray] using k
  obtain ⟨r,p,s⟩ := Metric.isOpen_iff.mp op _ m
  have z : 1+r/2 ∈ Metric.ball (1:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt];constructor <;> linarith
  exact ⟨i,(h.members _ _).mpr l,1+r/2,by linarith,((h.closed g).signs _ _ (inside.mp (s z))).mpr l⟩

theorem describes.compact (h : V.describes U) (bd : IsCompact (closure U)) (g : V.Part) :
    IsCompact (closure (V.shape g)) := by
  obtain ⟨x,_,eq⟩ := h.parts g
  rw [eq]
  exact bd.of_isClosed_subset isClosed_closure (closure_mono (connectedComponentIn_subset _ _))

theorem describes.ends (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U))
    (g : V.Part) (d : Fin 3) : V.lowEnd g d < V.highEnd g d ∧
    (fun z : Space => z d) '' V.shape g = Ioo (V.lowEnd g d) (V.highEnd g d) := by
  obtain ⟨u,m,eq⟩ := h.parts g
  have oc : IsOpen (V.shape g) := eq ▸ op.connectedComponentIn
  have cc : IsConnected (V.shape g) := eq ▸ isConnected_connectedComponentIn_iff.mpr m
  obtain ⟨x,hx,y,hy,l,e⟩ := Clip.projected_interval oc (h.compact bd g) cc d
  have sub : V.shape g ⊆ (fun z : Space => z d) ⁻¹' Icc (x d) (y d) :=
    fun z hz => Ioo_subset_Icc_self (e.subset ⟨z,hz,rfl⟩)
  have w := closure_minimal sub (isClosed_Icc.preimage (continuous_apply _))
  obtain ⟨i,hi,t,p,f⟩ := h.extend g hx.1
  obtain ⟨j,hj,s,q,r⟩ := h.extend g hy.1
  have t1 : x d ≤ (1-t)*V.tab.point i d+t*x d := (w f).1
  have t2 : (1-s)*V.tab.point j d+s*y d ≤ y d := (w r).2
  have a : V.lowEnd g d = x d :=
    ((Finset.inf'_le (fun i => V.tab.point i d) hi).trans (show V.tab.point i d ≤ x d by nlinarith only [t1,p])).antisymm
      (Finset.le_inf' _ _ (fun z hz => (w ((h.members _ _).mp hz)).1))
  have b : V.highEnd g d = y d :=
    (Finset.sup'_le _ _ (fun z hz => (w ((h.members _ _).mp hz)).2)).antisymm
      ((show y d ≤ V.tab.point j d by nlinarith only [t2,q]).trans
        (Finset.le_sup' (fun i => V.tab.point i d) hj))
  rw [a,b]; exact ⟨l,e⟩

end View
end SmallCover.Draft.Panels
