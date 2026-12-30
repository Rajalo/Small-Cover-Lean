import SmallCover.Draft.PanelGroups
import SmallCover.Draft.PanelBands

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
abbrev Vertex := (u : Coord) × (V.voxel u).Part
def address (x : V.Vertex) := x.1
def patch (x : V.Vertex) := (V.voxel x.1).shape x.2
variable {V}

theorem describes.atoms (h : V.describes U) : Atoms U V.address V.patch where
  component i := (h.cut 0 i.1).parts i.2
  cover := by
    rintro x ⟨m,o⟩
    have l : x ∈ win 0 (low x) := by
      intro j
      simp only [low,Nat.cast_zero,add_zero]
      exact ⟨o j,Int.lt_floor_add_one _⟩
    obtain ⟨g,e⟩ := (h.cut 0 (low x)).locate ⟨m,l⟩
    exact mem_iUnion.mpr ⟨⟨low x,g⟩,e⟩
  unique := by
    rintro ⟨a,i⟩ ⟨c,j⟩ e
    change (V.voxel a).shape i = (V.voxel c).shape j at e
    obtain ⟨x,hx,ax⟩ := (h.cut 0 a).parts i
    obtain ⟨y,hy,cy⟩ := (h.cut 0 c).parts j
    have q : x ∈ connectedComponentIn (U ∩ win 0 c) y := by
      rw [← cy,← e,ax]; exact mem_connectedComponentIn hx
    have eq := (voxel_floor hx.2).1.symm.trans
      (voxel_floor (connectedComponentIn_subset _ _ q).2).1
    subst c
    rw [(h.cut 0 a).unique e]

theorem describes.finite (h : V.describes (interior P)) {O : Finset (Set Space)}
    (old : ∀ B ∈ O, Good P b B) (cov : P ⊆ covered O) : Finite V.Vertex := by
  obtain ⟨v,e⟩ := Clip.Cursor.benchmarks old cov
  let F := {a : Coord | (interior P ∩ win 0 a).Nonempty}
  have g : F.Finite := (voxel_count O v e).1
  letI : Finite ↥F := g
  let w : ((a : ↥F) × (V.voxel a.val).Part) → V.Vertex := fun x => ⟨x.1.val,x.2⟩
  apply Finite.of_surjective w
  rintro ⟨a,i⟩
  obtain ⟨x,m,_⟩ := (h.cut 0 a).parts i
  exact ⟨⟨⟨a,x,m⟩,i⟩,rfl⟩

theorem describes.print (h : V.describes (interior P)) (co : IsCompact P) (b a)
    {D : Set Space} (m : ∃ x ∈ interior P ∩ win b a, D = region P b a x) :
    let B := V.cut b a
    ∃ g : B.Part, closure (B.shape g) = D ∧
      Complex3.MeshOf (output B.row Table.list B.fallback (B.wall g)) D := by
  intro B
  obtain ⟨x,hx,rfl⟩ := m
  obtain ⟨g,j⟩ := (h.cut b a).locate hx
  obtain ⟨y,_,e⟩ := (h.cut b a).parts g
  have eq : B.shape g = connectedComponentIn (interior P ∩ win b a) x := by
    rw [e] at j
    exact e.trans (connectedComponentIn_eq j)
  have cp : IsCompact (closure (interior P ∩ win b a)) :=
    co.of_isClosed_subset isClosed_closure
      (closure_minimal (inter_subset_left.trans interior_subset) co.isClosed)
  refine ⟨g,congrArg closure eq,?_⟩
  rw [region,← eq]
  exact (h.cut b a).mesh (isOpen_interior.inter (win_open _ _)) cp g

end View
end SmallCover.Draft.Panels
