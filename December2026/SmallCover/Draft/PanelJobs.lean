import SmallCover.Draft.PanelFaces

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
abbrev Job (b : ℕ) := (u : Coord) × (V.cut b u).Part
def readJob (b : ℕ) (v : V.Job b) : Key3 :=
  (v.1,closure ((V.cut b v.1).shape v.2))
def render (b : ℕ) (v : V.Job b) :=
  let D := V.cut b v.1
  output D.row Table.list D.fallback (D.wall v.2)

def related (b : ℕ) (x : V.Vertex) (v : V.Job b) : Prop :=
  v.1 ∈ startsAt b x.1 ∧ ∃ i ∈ x.2.val,
    (V.cut b v.1).wall v.2 (tag (V.cut b v.1).row i.val) = true

variable {V}
theorem describes.inject (h : V.describes U) (op : IsOpen U) :
    Function.Injective (V.readJob b) := by
  rintro ⟨a,u⟩ ⟨c,v⟩ e
  obtain rfl : a = c := congrArg Prod.fst e
  have z : closure ((V.cut b a).shape u) = closure ((V.cut b a).shape v) := congrArg Prod.snd e
  obtain ⟨x,hx,m⟩ := (h.cut b a).parts u
  obtain ⟨y,_,g⟩ := (h.cut b a).parts v
  rw [m,g] at z
  have f : x ∈ closure (connectedComponentIn (U ∩ win b a) y) :=
    z ▸ subset_closure (mem_connectedComponentIn hx)
  obtain ⟨w,l,r⟩ := mem_closure_iff.mp f _ (op.inter (win_open b a)).connectedComponentIn
    (mem_connectedComponentIn hx)
  have t := m.trans (((connectedComponentIn_eq l).trans (connectedComponentIn_eq r).symm).trans g.symm)
  rw [(h.cut b a).unique t]

theorem describes.render (h : V.describes (interior P)) (co : IsCompact P) (v : V.Job b) :
    Complex3.MeshOf (V.render b v) (V.readJob b v).2 :=
  (h.cut b v.1).mesh (isOpen_interior.inter (win_open _ _))
    (co.of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans interior_subset) co.isClosed)) _

theorem describes.sound (h : V.describes (interior P)) (v : V.Job b) :
    ∃ x ∈ interior P ∩ win b v.1, (V.readJob b v).2 = region P b v.1 x := by
  obtain ⟨x,m,e⟩ := (h.cut b v.1).parts v.2
  exact ⟨x,m,congrArg closure e⟩

theorem describes.names (h : V.describes (interior P)) (j : Key3)
    (k : ∃ y ∈ interior P ∩ win b j.1, j.2 = region P b j.1 y) :
    ∃! v : V.Job b, V.readJob b v = j := by
  obtain ⟨y,m,e⟩ := k
  obtain ⟨g,a⟩ := (h.cut b j.1).locate m
  obtain ⟨x,_,z⟩ := (h.cut b j.1).parts g
  rw [z] at a
  have eq : V.readJob b ⟨j.1,g⟩ = j :=
    Prod.ext rfl ((congrArg closure (z.trans (connectedComponentIn_eq a))).trans e.symm)
  exact ⟨_,eq,fun v f => h.inject isOpen_interior (f.trans eq.symm)⟩

theorem describes.incidence (h : V.describes (interior P)) (x : V.Vertex) (v : V.Job b) :
    V.related b x v ↔ V.readJob b v ∈ h.atoms.jobRow b x := by
  let D := V.cut b v.1
  let W := V.voxel x.1
  have test (i : W.Node) : D.wall v.2 (tag D.row i.val) = true ↔
      W.tab.point i ∈ (V.readJob b v).2 := by
    rw [tag_eq]; exact (h.cut b v.1).closed v.2 _
  obtain ⟨y,m,e⟩ := h.sound v
  constructor
  · rintro ⟨p,i,hi,q⟩
    have inA : W.tab.point i ∈ V.patch x := mem_iUnion₂.mpr ⟨_,hi,W.tab.own i⟩
    have inside : V.patch x ⊆ interior P ∩ win b v.1 := fun _ t =>
      ⟨(h.atoms.inside x t).1,copied_atom.mp p (h.atoms.inside x t).2⟩
    have g := (test i).mp q
    rw [e] at g
    apply (h.atoms.job_mem _ _).mpr
    refine ⟨y,m,e,?_⟩
    rw [e,same_region (h.atoms.inside_off x inA) g]
    exact ((h.atoms.connected x).subset_connectedComponentIn inA inside).trans subset_closure
  · intro g
    obtain ⟨t,sub,_⟩ := h.atoms.site g
    refine ⟨send_iff.mpr (inside_iff.mpr t),?_⟩
    have ne : x.2.val.Nonempty := by
      obtain ⟨u,m⟩ := h.atoms.inhabited x
      obtain ⟨j,jm,_⟩ := mem_iUnion₂.mp m
      exact ⟨j,jm⟩
    obtain ⟨i,hi⟩ := ne
    exact ⟨i,hi,(test i).mpr (sub (mem_iUnion₂.mpr ⟨i,hi,W.tab.own i⟩))⟩

end View
end SmallCover.Draft.Panels
