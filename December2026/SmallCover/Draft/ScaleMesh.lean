import SmallCover.Draft.ShiftedListing
import SmallCover.Draft.PhysicalUnits

/-! Rescale the actual vertex triples before computing the radix. Cross products are compared over the reals, so cancellation in reduced rational input fractions does not matter. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
variable {b m : ℕ} {M : Fin m → Triple} {P U : Set Space}

def rescale (b : ℕ) (p : Triple) : Triple := fun i j => b*p i j
def shape (p : Triple) (i j : Fin 3) : ℝ :=
  ((p 1 i:ℝ)-p 0 i)*((p 2 j:ℝ)-p 0 j) - ((p 2 i:ℝ)-p 0 i)*((p 1 j:ℝ)-p 0 j)

theorem zero_area (p : Triple) (i j : Fin 3) :
    minor2 (tripleFrame p).a (tripleFrame p).b i j = 0 ↔ shape p i j = 0 := by
  have a (k) : ((tripleFrame p).a k:ℝ) = (tripleFrame p).h*((p 1 k:ℝ)-p 0 k) := by
    linarith only [triple_equation p k 1 0,triple_equation p k 0 0]
  have c (k) : ((tripleFrame p).b k:ℝ) = (tripleFrame p).h*((p 2 k:ℝ)-p 0 k) := by
    linarith only [triple_equation p k 0 1,triple_equation p k 0 0]
  have e : (minor2 (tripleFrame p).a (tripleFrame p).b i j:ℝ) =
      ((tripleFrame p).h:ℝ)^2 * shape p i j := by
    simp only [minor2,Int.cast_sub,Int.cast_mul,a,c,shape]
    ring
  have nz : ((tripleFrame p).h:ℝ) ≠ 0 := by exact_mod_cast (tripleFrame p).pos.ne'
  have z (j : ℤ) : j = 0 ↔ (j:ℝ) = 0 := by simp
  rw [z,e,mul_eq_zero,or_iff_right (pow_ne_zero _ nz)]

theorem rescale_minor (hb : 0 < b) (p : Triple) (i j : Fin 3) :
    let F := tripleFrame p
    let R := tripleFrame (rescale b p)
    minor2 R.a R.b i j = 0 ↔ minor2 F.a F.b i j = 0 := by
  intro F R
  have e : shape (rescale b p) i j = (b:ℝ)^2 * shape p i j := by
    simp only [shape,rescale,Rat.cast_mul,Rat.cast_natCast]; ring
  rw [zero_area,zero_area,e,mul_eq_zero,or_iff_right (by positivity : (b:ℝ)^2 ≠ 0)]

theorem simplex_scale (hb : 0 < b) (p : Triple) :
    simplex (rescale b p) = zoom 0 hb '' simplex p := by
  rw [simplex,simplex,image_image]
  apply congrArg (fun f : ℝ × ℝ → Space => f '' _)
  funext r i
  simp [rescale,loc,zoom]; ring

theorem vertex_scale (hb : 0 < b) (p : Triple) :
    vertices (rescale b p) = (vertices p).image (zoom 0 hb) := by
  rw [vertices,vertices,Finset.image_image]
  apply congrArg (fun f => Finset.univ.image f)
  funext i j
  simp [rescale,vertexAt,zoom]

theorem scale_simplicial (hb : 0 < b) (S : Simplicial M U) :
    Simplicial (rescale b ∘ M) (zoom 0 hb '' U) := by
  let f := zoom (0:Space) hb
  have faces (i) : allFaces (rescale b ∘ M) i = rescale b (allFaces M i) := rfl
  constructor
  · intro x
    obtain ⟨y,rfl⟩ := f.surjective x
    rw [← Homeomorph.image_frontier]
    change f y ∈ f '' frontier U ↔ _
    rw [f.injective.mem_set_image,S.front]
    simp only [Function.comp_apply,simplex_scale hb,f,(zoom (0:Space) hb).injective.mem_set_image]
  · intro i
    obtain ⟨k,h⟩ := S.proper i
    refine ⟨k,?_⟩
    change faceNormal (tripleFrame (rescale b (M i))) k ≠ 0
    fin_cases k <;> exact fun a => h ((rescale_minor hb _ _ _).mp a)
  · intro x i j
    rw [faces,faces,simplex_scale hb,simplex_scale hb]
    obtain ⟨y,rfl⟩ := f.surjective x
    unfold f
    rw [(zoom _ hb).injective.mem_set_image,(zoom _ hb).injective.mem_set_image]
    intro g k
    obtain ⟨r,m,a,c⟩ := S.shared _ _ _ g k
    refine ⟨r,?_⟩
    rw [faces,simplex_scale hb,vertex_scale hb,vertex_scale hb,vertex_scale hb]
    exact ⟨mem_image_of_mem _ m,Finset.image_mono _ a,Finset.image_mono _ c⟩

end SmallCover.Draft.Clip.Position
