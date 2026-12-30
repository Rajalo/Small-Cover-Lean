import SmallCover.Draft.WindowCandidates

/-! An open-material patch has a unique incident component in each
of its incident voxels. The input is an actual decomposition into voxel
components. This result does not require a surface mesh or genericity. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

variable {I : Type*} [Fintype I] {A : I → Set (Pt d)} {k : I → Index d}
  {a c : Index d} {F : Set (Pt d)}

theorem voxel_closure (h : bounds a x) : x ∈ closure (win 0 a) := by
  have eq : win 0 a = univ.pi (fun i => Ioo (a i:ℝ) (a i + (1:ℝ))) := by
    ext p
    simp only [win,mem_setOf,mem_univ_pi,mem_Ioo,Nat.cast_zero,add_zero]
  rw [eq,closure_pi_set,mem_univ_pi]
  intro j
  rw [closure_Ioo (by linarith : (a j:ℝ) ≠ a j + 1)]
  exact h j

theorem point_incidence (h : Atoms S k A) (op : IsOpen S)
    (hx : x ∈ S) (ha : bounds a x) : ∃! i, k i = a ∧ x ∈ closure (A i) := by
  let J := {i : I // k i = a}
  have sub : S ∩ win 0 a ⊆ ⋃ i : J, A i.val := by
    intro p hp
    have u := voxel_floor hp.2
    obtain ⟨i,hi⟩ := mem_iUnion.mp (h.cover ⟨hp.1,u.2⟩)
    exact mem_iUnion.mpr ⟨⟨i,(voxel_floor (h.inside i hi).2).1.symm.trans u.1⟩,hi⟩
  have inU := closure_mono sub (op.inter_closure ⟨hx,voxel_closure ha⟩)
  rw [closure_iUnion_of_finite] at inU
  obtain ⟨i,hi⟩ := mem_iUnion.mp inU
  exact ⟨i.val,⟨i.property,hi⟩,fun j hj => h.common_voxel op hx hj.2 hi
    (hj.1.trans i.property.symm)⟩

theorem patch_atom (h : Atoms S k A) (op : IsOpen S) (con : IsConnected F)
    (sub : F ⊆ S) (onFace : ∀ w ∈ F, bounds a w) :
    ∃! i, k i = a ∧ F ⊆ closure (A i) := by
  obtain ⟨p,hp⟩ := con.1
  obtain ⟨i,⟨ki,pi⟩,uniq⟩ := point_incidence h op (sub hp) (onFace p hp)
  let J := {j : I | k j = a ∧ j ≠ i}
  let V := ⋃ j ∈ J, closure (A j)
  have closed : IsClosed V := (Set.toFinite J).isClosed_biUnion (fun _ _ => isClosed_closure)
  have cov : F ⊆ closure (A i) ∪ V := by
    intro w hw
    obtain ⟨j,⟨kj,uj⟩,_⟩ := point_incidence h op (sub hw) (onFace w hw)
    by_cases e : j = i
    · exact .inl (e ▸ uj)
    exact .inr (mem_iUnion₂.mpr ⟨j,⟨kj,e⟩,uj⟩)
  refine ⟨i,⟨ki,?_⟩,fun j hj => uniq j ⟨hj.1,hj.2 hp⟩⟩
  intro w hw
  rcases cov hw with u|v
  · exact u
  obtain ⟨z,hz,t,s⟩ := isPreconnected_closed_iff.mp con.2 _ _ isClosed_closure closed cov
    ⟨p,hp,pi⟩ ⟨w,hw,v⟩
  obtain ⟨j,g,r⟩ := mem_iUnion₂.mp s
  exact False.elim (g.2 (h.common_voxel op (sub hz) r t (g.1.trans ki.symm)))

theorem across_bounds (ax : across a c x) : bounds a x ∧ bounds c x ∧ a ≠ c := by
  obtain ⟨t,e,g⟩ := ax
  have pair (j : Fin d) : ((a j:ℝ) ≤ x j ∧ x j ≤ a j + (1:ℝ)) ∧
      ((c j:ℝ) ≤ x j ∧ x j ≤ c j + (1:ℝ)) := by
    by_cases b : j = t
    · subst j
      rcases e with ⟨eq,point⟩|⟨eq,point⟩
      · have h : (a t:ℝ)+1 = c t := by exact_mod_cast eq
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
      · have h : (c t:ℝ)+1 = a t := by exact_mod_cast eq
        exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    obtain ⟨eq,l,r⟩ := g j b
    rw [← eq]
    exact ⟨⟨l.le,r.le⟩,l.le,r.le⟩
  refine ⟨fun j => (pair j).1,fun j => (pair j).2,?_⟩
  rintro rfl
  rcases e with u|u <;> omega

theorem patch_edge (h : Atoms S k A) (op : IsOpen S) (con : IsConnected F)
    (sub : F ⊆ S) (onFace : ∀ w ∈ F, across a c w) :
    ∃ i j, i ≠ j ∧ k i = a ∧ k j = c ∧ F ⊆ closure (A i) ∩ closure (A j) ∧
      faceEdge S k A i j := by
  obtain ⟨p,hp⟩ := con.1
  obtain ⟨i,⟨ki,t⟩,_⟩ := patch_atom h op con sub (fun w u => (across_bounds (onFace w u)).1)
  obtain ⟨j,⟨kj,v⟩,_⟩ := patch_atom h op con sub (fun w u => (across_bounds (onFace w u)).2.1)
  have ne : i ≠ j := fun e => (across_bounds (onFace p hp)).2.2
    (ki.symm.trans ((congrArg k e).trans kj))
  obtain ⟨ε,pos,s⟩ := Metric.isOpen_iff.mp op _ (sub hp)
  exact ⟨i,j,ne,ki,kj,subset_inter t v,p,by rw [ki,kj]; exact onFace p hp,t hp,v hp,ε,pos,s,
    h.fill (t hp) pos s,h.fill (v hp) pos s⟩

end SmallCover.Draft.Grid
