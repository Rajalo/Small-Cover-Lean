import SmallCover.Draft.PlaneCriterion
import SmallCover.Draft.TriangleCarriers

/-! Affine coordinates on triangles, edges and vertices. A normal constant on the vertices is constant on the whole simplex. The same test recovers both homogeneous direction equations. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Events Set
namespace Position
def vertexAt (p : Triple) (j : Fin 3) : Space := fun i => p j i
def vertices (p : Triple) : Finset Space := Finset.univ.image (vertexAt p)
def loc (p : Triple) (r : ℝ × ℝ) : Space := fun j =>
  (p 0 j:ℝ)+r.1*((p 1 j:ℝ)-p 0 j)+r.2*((p 2 j:ℝ)-p 0 j)
def simplex (p : Triple) := loc p '' (Icc ((0,0):ℝ × ℝ) (1,1) ∩ {r | r.1+r.2 ≤ 1})
def aligned (n : Space) (p : Triple) :=
  ∀ i, eval n (vertexAt p i) = eval n (vertexAt p 0)

theorem triangle_closed (p : Triple) : IsClosed (simplex p) := by
  apply IsCompact.isClosed
  apply IsCompact.image (isCompact_Icc.inter_right (isClosed_le
    (continuous_fst.add continuous_snd) continuous_const))
  unfold loc
  fun_prop

theorem at_point {n : Space} {p : Triple} (h : aligned n p) {x} (m : x ∈ simplex p) :
    eval n x = eval n (vertexAt p 0) := by
  obtain ⟨r,_,rfl⟩ := m
  have f : eval n (loc p r) = eval n (vertexAt p 0)+
      r.1*(eval n (vertexAt p 1)-eval n (vertexAt p 0))+
      r.2*(eval n (vertexAt p 2)-eval n (vertexAt p 0)) := by
    unfold eval
    simp only [← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    unfold loc vertexAt
    ring
  rw [f,h 1,h 2]; ring

theorem inherited_plane {n : Space} {p t : Triple} (h : aligned n p)
    (sub : vertices t ⊆ vertices p) : aligned n t := by
  have a (i) : eval n (vertexAt t i) = eval n (vertexAt p 0) := by
    obtain ⟨j,_,r⟩ := Finset.mem_image.mp (sub (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [← r]; exact h _
  exact fun i => (a _).trans (a 0).symm

theorem direction (n : Space) (p : Triple) (i : Fin 3) (a : Vec)
    (e : ∀ j, (a j:ℝ) = (tripleFrame p).h*((p i j:ℝ)-p 0 j)) :
    orth n a = (tripleFrame p).h*(eval n (vertexAt p i)-eval n (vertexAt p 0)) := by
  unfold orth eval vertexAt
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [e]; ring

theorem perp_iff (n : Space) (p : Triple) :
    aligned n p ↔ orth n (tripleFrame p).a = 0 ∧ orth n (tripleFrame p).b = 0 := by
  have a : ∀ j, ((tripleFrame p).a j:ℝ) = (tripleFrame p).h*((p 1 j:ℝ)-p 0 j) := by
    intro j
    linarith only [triple_equation p j 1 0,triple_equation p j 0 0]
  have b : ∀ j, ((tripleFrame p).b j:ℝ) = (tripleFrame p).h*((p 2 j:ℝ)-p 0 j) := by
    intro j
    linarith only [triple_equation p j 0 1,triple_equation p j 0 0]
  have nz : ((tripleFrame p).h:ℝ) ≠ 0 := by exact_mod_cast (tripleFrame p).pos.ne'
  rw [direction n _ _ _ a,direction n _ _ _ b]
  simp only [mul_eq_zero,nz,false_or,sub_eq_zero]
  constructor
  · exact fun h => ⟨h 1,h 2⟩
  rintro ⟨w,k⟩ i
  fin_cases i
  · rfl
  · exact w
  exact k

def normal (p : Triple) : Space := fun j => faceNormal (tripleFrame p) j
theorem plane_aligned (p : Triple) : aligned (normal p) p := by
  rw [perp_iff]
  simpa [orth,normal,dotZ] using (show
      (dotZ (faceNormal (tripleFrame p)) (tripleFrame p).a:ℝ) = 0 ∧
      (dotZ (faceNormal (tripleFrame p)) (tripleFrame p).b:ℝ) = 0 from by
      exact_mod_cast normal_orth (tripleFrame p))
end Position

end SmallCover.Draft.Clip
