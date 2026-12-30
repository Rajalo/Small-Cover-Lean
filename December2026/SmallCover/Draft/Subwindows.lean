import SmallCover.Draft.FaceGraph

/-! Restriction to an open window. A shared face remains an interior
face precisely when both voxels are retained. No edges need to be
recomputed from the geometry after selecting the window. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

variable {I : Type*} {A : I → Set (Pt d)} {k : I → Index d} {a c z₀ : Index d}
  {b : ℕ}

abbrev kept (k : I → Index d) (b : ℕ) (z₀ : Index d) := {i : I // win 0 (k i) ⊆ win b z₀}

theorem voxel_limits (inc : win 0 a ⊆ win b z₀) (t : Fin d) :
    (z₀ t:ℝ) ≤ a t ∧ (a t:ℝ) ≤ z₀ t + (b:ℝ) := by
  let u : Pt d := fun i => (a i:ℝ)+1/2
  have g : u ∈ win 0 a := by
    intro i
    simp only [u,Nat.cast_zero,add_zero]
    constructor <;> linarith
  obtain ⟨eq,f⟩ := voxel_floor g
  obtain ⟨j,rfl⟩ := (placements f z₀).mp (inc g)
  have w : (j t).val ≤ b := Nat.le_of_lt_succ (j t).isLt
  have v : ⌊u t⌋ = a t := congrFun eq t
  simp only [pos,v,Int.cast_sub,Int.cast_natCast]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (j t).val,show ((j t).val:ℝ) ≤ b by exact_mod_cast w]

theorem across_inside (ax : across a c x) (u : win 0 a ⊆ win b z₀)
    (v : win 0 c ⊆ win b z₀) : x ∈ win b z₀ := by
  obtain ⟨t,caseT,other⟩ := ax
  intro j
  have e := voxel_limits u j
  have f := voxel_limits v j
  by_cases g : j = t
  · subst j
    rcases caseT with ⟨eq,h⟩|⟨eq,h⟩
    · have ne : (a t:ℝ)+1 = c t := by exact_mod_cast eq
      constructor <;> linarith
    · have ne : (c t:ℝ)+1 = a t := by exact_mod_cast eq
      constructor <;> linarith
  · obtain ⟨_,lo,hi⟩ := other j g
    constructor <;> linarith

theorem Atoms.restrict (h : Atoms S k A) (b : ℕ) (a : Index d) :
    Atoms (S ∩ win b a) (fun i : kept k b a => k i.val) (fun i => A i.val) where
  component i := by
    obtain ⟨p,hp,g⟩ := h.component i.val
    have eq : (S ∩ win b a) ∩ win 0 (k i.val) = S ∩ win 0 (k i.val) :=
      Subset.antisymm (fun _ t => ⟨t.1.1,t.2⟩) (fun _ t => ⟨⟨t.1,i.property t.2⟩,t.2⟩)
    rw [eq]
    exact ⟨p,hp,g⟩
  cover := by
    intro p hp
    obtain ⟨i,u⟩ := mem_iUnion.mp (h.cover ⟨hp.1.1,hp.2⟩)
    exact mem_iUnion.mpr ⟨⟨i,voxel_inside (h.inside i u).2 hp.1.2⟩,u⟩
  unique := fun _ _ e => Subtype.ext (h.unique e)

theorem original_edges (h : Atoms S k A) (op : IsOpen S) (i j : kept k b a) :
    faceEdge (S ∩ win b a) (fun t : kept k b a => k t.val) (fun t => A t.val) i j ↔
    faceEdge S k A i.val j.val := by
  constructor
  · rintro ⟨w,hw,p,q,ε,g,sub,u,v⟩
    exact ⟨w,hw,p,q,ε,g,sub.trans inter_subset_left,u,v⟩
  rintro ⟨w,hw,p,q,ε,g,sub,_,_⟩
  have h' := h.restrict b a
  have inc : w ∈ S ∩ win b a := ⟨sub (mem_ball_self g),across_inside hw i.property j.property⟩
  obtain ⟨δ,pos,incl⟩ := Metric.isOpen_iff.mp (op.inter (win_open b a)) w inc
  exact ⟨w,hw,p,q,δ,pos,incl,h'.fill (i:=i) p pos incl,h'.fill (i:=j) q pos incl⟩

variable [Fintype I]

def induced (S : Set (Pt d)) (k : I → Index d) (A : I → Set (Pt d)) (b : ℕ)
    (a : Index d) (i j : kept k b a) := faceEdge S k A i.val j.val

theorem window_paths (h : Atoms S k A) (op : IsOpen S) {i j : kept k b a}
    (hx : x ∈ (S ∩ win b a) ∩ closure (A i.val))
    (hy : y ∈ (S ∩ win b a) ∩ closure (A j.val)) :
    y ∈ connectedComponentIn (S ∩ win b a) x ↔ ReflTransGen (induced S k A b a) i j := by
  have eq : faceEdge (S ∩ win b a) (fun t : kept k b a => k t.val) (fun t => A t.val) =
      induced S k A b a := funext fun u => funext fun v => propext (original_edges h op u v)
  rw [← eq]
  exact face_components (h.restrict b a) (op.inter (win_open b a)) hx hy

end SmallCover.Draft.Grid
