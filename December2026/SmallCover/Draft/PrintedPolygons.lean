import SmallCover.Draft.FiniteCitations
import SmallCover.Draft.PlanarEPTAS
import SmallCover.Draft.Convention

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme.Citations
set_option maxHeartbeats 2000000

open Set Grid Events
open Exchange Density Relation

/-! Input polygons are compact regular domains with connected interior,
a finite straight boundary and a local arc at every boundary point. -/
def straight (P : Set XY) := ∃ (n : ℕ) (a b : Fin n → XY),
  frontier P = ⋃ i, segment ℝ (a i) (b i)
def localArc (F : Set XY) (p : XY) :=
  ∃ (U : Set XY) (f : ℝ → XY), IsOpen U ∧ p ∈ U ∧ f 0 = p ∧
    ContinuousOn f (Icc (-1) 1) ∧ InjOn f (Icc (-1) 1) ∧
    F ∩ U ⊆ f '' Icc (-1) 1 ∧ f '' Icc (-1) 1 ⊆ F
structure Polygon (P : Set XY) : Prop where
  cp : IsCompact P
  reg : closure (interior P) = P
  joined : IsConnected (interior P)
  finiteEdges : straight P
  arc : ∀ x ∈ frontier P, localArc (frontier P) x

variable {P : Set XY}
theorem Polygon.change (h : Polygon P) (e : XY ≃ₜ XY)
    (aff : ∀ x y r s, r+s = (1:ℝ) → e (r • x + s • y) = r • (e x) + s • (e y)) :
    Polygon (e '' P) := by
  have seg (x y) : e '' segment ℝ x y = segment ℝ (e x) (e y) := by
    ext z
    constructor
    · rintro ⟨_,⟨r,s,hr,hs,t,rfl⟩,rfl⟩
      exact ⟨r,s,hr,hs,t,(aff x y r s t).symm⟩
    rintro ⟨r,s,hr,hs,t,rfl⟩
    exact ⟨_,⟨r,s,hr,hs,t,rfl⟩,aff _ _ _ _ t⟩
  refine ⟨h.cp.image e.continuous,?_,?_,?_,?_⟩
  · rw [← e.image_interior,← e.image_closure,h.reg]
  · rw [← e.image_interior];exact h.joined.image _ e.continuous.continuousOn
  · obtain ⟨n,a,b,w⟩ := h.finiteEdges
    refine ⟨n,e ∘ a,e ∘ b,?_⟩
    rw [← e.image_frontier,w,image_iUnion]
    exact iUnion_congr fun i => seg _ _
  rw [← e.image_frontier]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨U,f,op,xu,g,c,k,s,t⟩ := h.arc x hx
  refine ⟨e '' U,(fun t => e (f t)),e.isOpenMap _ op,mem_image_of_mem _ xu,congrArg e g,
    e.continuous.comp_continuousOn c,fun _ hx _ hy v => k hx hy (e.injective v),?_,?_⟩
  · rw [← image_inter e.injective,← image_image e f]; exact image_mono s
  rw [← image_image e f]; exact image_mono t

def shrink {s : ℝ} (p : 0 < s) : XY ≃ₜ XY where
  toFun x i := x i / s
  invFun x i := x i*s
  left_inv x := by funext i;simp [div_mul_cancel₀ _ p.ne']
  right_inv x := by funext i;simp [mul_div_cancel_right₀ _ p.ne']
  continuous_toFun := by apply continuous_pi;intro i;fun_prop
  continuous_invFun := by apply continuous_pi;intro i;fun_prop
theorem unit_domain (h : Polygon P) {s : ℝ} (p : 0 < s) :
    Polygon (shrink p '' P) := by
  apply h.change
  intro x y r t _
  ext i
  simp [shrink];ring

open Ray Logic in
theorem transformed {P : Set Plane} (h : Polygon (polyXY P)) {q : ℕ} (p : 0 < q)
    (a : Origin) : Polygon (tileXY a q P) := by
  let v : XY := fun i => (a i:ℝ)
  have eq : tileXY a q P = zoom v p '' polyXY P := by
    unfold tileXY polyXY localSet
    rw [image_image,image_image]
    apply congrArg (fun f : Plane → XY => f '' P)
    funext x i
    fin_cases i <;> rfl
  rw [eq]
  apply h.change
  intro x y r t e
  ext i
  change (q:ℝ)*(r*x i+t*y i-v i) = r*((q:ℝ)*(x i-v i))+t*((q:ℝ)*(y i-v i))
  linear_combination (q:ℝ)*v i*e

end SmallCover.Draft.Scheme.Citations


