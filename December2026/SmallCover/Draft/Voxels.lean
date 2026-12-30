import SmallCover.Draft.AxisPaths

/-! Incidences of true voxel components. Around an interior point of
the material in the closure of an atom, the atom fills the whole local
open side of its voxel. This statement includes points on grid edges. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

variable {I : Type*} {A : I → Set (Pt d)} {k : I → Index d} {i j : I}

structure Atoms (S : Set (Pt d)) (k : I → Index d) (A : I → Set (Pt d)) : Prop where
  component : ∀ i, ∃ z ∈ S ∩ win 0 (k i), A i = connectedComponentIn (S ∩ win 0 (k i)) z
  cover : S ∩ off d ⊆ ⋃ i, A i
  unique : Function.Injective A

theorem Atoms.inside (h : Atoms S k A) (i : I) : A i ⊆ S ∩ win 0 (k i) := by
  obtain ⟨z,_,e⟩ := h.component i
  rw [e]
  exact connectedComponentIn_subset .. 

theorem Atoms.inside_off (h : Atoms S k A) (i : I) : A i ⊆ S ∩ off d :=
  fun _ hp => ⟨(h.inside i hp).1,(voxel_floor (h.inside i hp).2).2⟩

theorem Atoms.connected (h : Atoms S k A) (i : I) : IsPreconnected (A i) := by
  obtain ⟨z,_,e⟩ := h.component i
  rw [e]
  exact isPreconnected_connectedComponentIn

theorem Atoms.dense (h : Atoms S k A) (op : IsOpen S) : S ⊆ closure (⋃ i, A i) :=
  fun x hx => closure_mono h.cover (op.inter_closure ⟨hx,dense_off x⟩)

theorem Atoms.identify (h : Atoms S k A) (hi : x ∈ A i) (hj : x ∈ A j) : i = j := by
  apply h.unique
  have e := (voxel_floor (h.inside i hi).2).1.symm.trans (voxel_floor (h.inside j hj).2).1
  obtain ⟨p,_,a⟩ := h.component i
  obtain ⟨q,_,b⟩ := h.component j
  rw [a,e] at hi ⊢
  rw [b] at hj ⊢
  exact (connectedComponentIn_eq hi).trans (connectedComponentIn_eq hj).symm

theorem voxel_convex (a : Index d) : Convex ℝ (win 0 a) := by
  intro u hu v hv s t hs ht eq i
  exact convex_Ioo (𝕜:=ℝ) (a i : ℝ) (a i + (↑(0:ℕ):ℝ) + 1) (hu i) (hv i) hs ht eq

theorem Atoms.fill (h : Atoms S k A) (hi : x ∈ closure (A i)) (hr : 0 < r)
    (sub : ball x r ⊆ S) : ball x r ∩ win 0 (k i) ⊆ A i := by
  obtain ⟨w,bw,aw⟩ := mem_closure_iff.mp hi _ isOpen_ball (mem_ball_self hr)
  have inw := (h.inside i aw).2
  obtain ⟨p,_,e⟩ := h.component i
  rw [e] at aw ⊢
  rw [connectedComponentIn_eq aw]
  exact ((convex_ball x r).inter (voxel_convex (k i))).isPreconnected.subset_connectedComponentIn
    ⟨bw,inw⟩ (inter_subset_inter_left_or_right sub)
  where
  inter_subset_inter_left_or_right {U V W : Set (Pt d)} (sub : U ⊆ V) : U ∩ W ⊆ V ∩ W :=
    fun _ g => ⟨sub g.1,g.2⟩

theorem Atoms.common_voxel (h : Atoms S k A) (op : IsOpen S) (hx : x ∈ S)
    (hi : x ∈ closure (A i)) (hj : x ∈ closure (A j)) (eq : k i = k j) : i = j := by
  obtain ⟨ε,hr,sub⟩ := Metric.isOpen_iff.mp op _ hx
  obtain ⟨w,bw,aw⟩ := mem_closure_iff.mp hi _ isOpen_ball (mem_ball_self hr)
  have inw := (h.inside i aw).2
  rw [eq] at inw
  exact h.identify aw (h.fill hj hr sub ⟨bw,inw⟩)

def bounds (a : Index d) (z : Pt d) := ∀ i, (a i:ℝ) ≤ z i ∧ z i ≤ a i + (1:ℝ)

theorem Atoms.limits (h : Atoms S k A) (hx : x ∈ closure (A i)) : bounds (k i) x := by
  have sub : A i ⊆ box (fun t => (k i t:ℝ)) 1 := by
    intro y hy t
    have g := (h.inside i hy).2 t
    exact ⟨g.1.le,by simpa using g.2.le⟩
  exact closure_minimal sub (box_closed _ _) hx

end SmallCover.Draft.Grid
