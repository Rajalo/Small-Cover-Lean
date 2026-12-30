import SmallCover.Draft.ActivePlanes
import SmallCover.Draft.KeepPosition

/-! Transversality of all active plane normals follows from the same rational mesh shift as in Lemma 16. This includes nonconvex edges and vertices of arbitrary valence. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Events Set
namespace Position
variable {n : ℕ} {U : Set Space} {M : Fin n → Triple}

theorem span_aligned {L : Set Space} (p : Triple) (a : ∀ v ∈ L, aligned v p)
    (v) (g : v ∈ Submodule.span ℝ L) : aligned v p := by
  induction g using Submodule.span_induction with
  | mem y h => exact a y h
  | zero => simp [aligned,eval]
  | add u v _ _ hu hv =>
    have e (x) : eval (u+v) x = eval u x + eval v x := by
      simp [eval,add_mul,Finset.sum_add_distrib]
    intro i; rw [e,e,hu i,hv i]
  | smul c v _ hv =>
    have e (x) : eval (c • v) x = c*eval v x := by
      simp [eval,mul_assoc,Finset.mul_sum]
    intro i; rw [e,e,hv i]

theorem shifted_position (S : Simplicial M U) : position (move M U) := by
  intro x
  refine ⟨_,plane_germ S x,?_⟩
  intro v r h
  by_cases m : x + offset M ∈ frontier U
  · obtain ⟨f,g,w⟩ := smallest S m
    have e : aligned v (allFaces M f) := by
      apply span_aligned _ _ v r
      rintro _ ⟨i,a,rfl⟩
      exact inherited_plane (plane_aligned _) (w _ a)
    obtain ⟨t,_,a⟩ := g
    have test : Transverse (tripleFrame (allFaces M f)) (free (move M U) x) := by
      apply rational_mesh_shift (allFaces M) f _ (low x) t.1 t.2
      rintro j ⟨k,u,_⟩
      have q : low x j = k := by simp [low,u]
      rw [q,← u]
      exact (congrFun a j).symm
    have z := (perp_iff _ _).mp e
    exact funext (test v h z.1 z.2)
  have emp : localPlanes M x = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro _ ⟨i,g,rfl⟩
    exact (m ((S.front _).mpr ⟨i,g⟩)).elim
  rwa [emp,Submodule.span_empty,Submodule.mem_bot] at r

theorem shift_cost (M : Fin n → Triple) :
    Expr (input (allFaces M)) (meshRadix (allFaces M)) (24840*n+1) := by
  have e := shift_work (allFaces M)
  convert e using 1
  simp [FaceId,Fintype.card_fun]
  ring

theorem all_planes (S : Simplicial M U) (l : List Step) (p : Blade) :
    ordinary (keep (move M U) l) p := by
  have h (A : Set Space) (g : position A) (t : List Step) : position (keep A t) := by
    induction t generalizing A with
    | nil => exact g
    | cons a t ih => exact ih _ (preserved g a.1 a.2)
  exact admissible (h _ (shifted_position S) l) _
end Position

end SmallCover.Draft.Clip
