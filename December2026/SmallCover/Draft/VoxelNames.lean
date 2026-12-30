import SmallCover.Draft.CapEdges

/-! The actual vertex type consists of returned voxel identifiers. The geometric interpretation is used only in proofs. No atom table is supplied. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
variable (C : Cutter) (D : Surface)
abbrev Vertex := {p : Ref // p.2 ∈ (voxel C D p.1).table}
def address (x : Vertex C D) := x.val.1
variable {C D} (h : C.ok D)
def interpret (h : C.ok D) (x : Vertex C D) : Set Space :=
  (( (voxel_table h x.val.1).2.1 _).mp x.property).choose
theorem denotes_vertex (x : Vertex C D) : denotes D x.val (interpret h x) :=
  (((voxel_table h x.val.1).2.1 _).mp x.property).choose_spec

theorem decode_vertex (x : Vertex C D) {U : Set Space}
    (a : denotes D x.val U) : interpret h x = U := by
  have z := voxel_set h x.val.1
  obtain ⟨v,g⟩ := denotes_vertex h x
  obtain ⟨w,f⟩ := a
  rw [← z] at v w
  exact (voxel C D x.val.1).no_collision v w g f

theorem identifiers : names (address C D) (interpret h) Subtype.val :=
  fun i => ⟨rfl,(denotes_vertex h i).2⟩

theorem reconstructed : Atoms D.material (address C D) (interpret h) := by
  refine ⟨fun i => (denotes_vertex h i).1,?_,?_⟩
  · rintro x ⟨hx,g⟩
    have a : x ∈ D.material ∩ win 0 (low x) :=
      ⟨hx,fun i => ⟨g i,by simp [low]⟩⟩
    have u : connectedComponentIn (D.material ∩ win 0 (low x)) x ∈
        rooms (D.material ∩ win 0 (low x)) := ⟨x,a,rfl⟩
    obtain ⟨v,⟨m,p⟩,_⟩ := (voxel_table h (low x)).2.2 _ u
    let i : Vertex C D := ⟨(low x,v),m⟩
    exact mem_iUnion.mpr ⟨i,(decode_vertex h i ⟨u,p⟩).symm.subset (mem_connectedComponentIn a)⟩
  intro i j e
  obtain ⟨a,b⟩ := denotes_vertex h i
  obtain ⟨c,d⟩ := denotes_vertex h j
  rw [e] at a b
  have u := room_info (D.op.inter (win_open 0 _)) ⟨_,a⟩
  have v := room_info (D.op.inter (win_open 0 _)) ⟨_,c⟩
  obtain ⟨x,hx⟩ := u.2.1.nonempty
  exact Subtype.ext (Prod.ext ((voxel_floor (u.2.2 hx).2).1.symm.trans
    (voxel_floor (v.2.2 hx).2).1) (min_unique b d))

theorem cap_tables (a : Coord) (i : Fin 3) (r : Fin (sectionAt C D a i).n) :
    ∃ x y : Vertex C D, x.val = endpoint C D a i r false ∧ y.val = endpoint C D a i r true ∧
      faceEdge D.material (address C D) (interpret h) x y :=
  cap_edge h a i (reconstructed h) (identifiers h) r

theorem strip_complete (a : Coord) (i : Fin 3) (x y : Vertex C D)
    (kx : x.val.1 = a) (ky : y.val.1 = next a i) {z : Space} (m : z ∈ D.material)
    (p : z ∈ strip a i) (lx : z ∈ closure (interpret h x)) (ly : z ∈ closure (interpret h y)) :
    ∃ r, x.val = endpoint C D a i r false ∧ y.val = endpoint C D a i r true := by
  have l : z ∈ ⋃ r, (sectionAt C D a i).cap r := (paired_caps h a i).symm.subset ⟨m,p⟩
  obtain ⟨r,hr⟩ := mem_iUnion.mp l
  obtain ⟨u,f,e,t⟩ := cap_vertex h a i (reconstructed h) (identifiers h) r false
  obtain ⟨v,g,d,s⟩ := cap_vertex h a i (reconstructed h) (identifiers h) r true
  have xx := (reconstructed h).common_voxel D.op m lx (t hr) (kx.trans f.symm)
  have yy := (reconstructed h).common_voxel D.op m ly (s hr) (ky.trans g.symm)
  exact ⟨r,xx.symm ▸ e,yy.symm ▸ d⟩

end SmallCover.Draft.Clip
