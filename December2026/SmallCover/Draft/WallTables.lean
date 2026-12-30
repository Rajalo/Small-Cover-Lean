import SmallCover.Draft.LocalTables

/-! Restrict the emitted endpoint pairs to a window. For every accepted address, the copied graph has exactly the required vertices and arcs. The global vertex type is finite by boundedness of the input. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Stars Grid Finset
variable {C : Cutter} {D : Surface} (h : C.ok D) {a : Coord} {b : ℕ}
  {P : Set Space} (L : Finset Coord)

include h in
theorem vertex_finite (p : D.material = interior P) {I : Type} (O : Finset I)
    (v : I → Space) (cover : ∀ x ∈ interior P, ∃ i ∈ O, x ∈ box (v i) b) :
    Finite (Vertex C D) := by
  have z := (voxel_count O v cover).1
  let l := z.toFinset
  have m (x : Vertex C D) : x.val ∈ sites C D l := by
    refine (sites_iff l _).mpr ⟨z.mem_toFinset.mpr ?_,x.property⟩
    obtain ⟨y,g,_⟩ := (reconstructed h).component x
    rw [p] at g
    exact ⟨y,g⟩
  exact Finite.of_injective (fun x => (⟨x.val,m x⟩ : ↥(sites C D l)))
    (fun _ _ e => Subtype.ext (congrArg (fun p : ↥(sites C D l) => p.val) e))

abbrev Slot (C : Cutter) (D : Surface) (b : ℕ) (a : Coord) := kept (address C D) b a
def raw (C : Cutter) (D : Surface) (L : Finset Coord) (b : ℕ) :=
  copies b Prod.fst (sites C D L)
def arcs (C : Cutter) (D : Surface) (L : Finset Coord) (b : ℕ) :=
  walls b Prod.fst (edges C D L)

theorem local_key (ok : a ∈ groups L b) (x : Slot C D b a) : x.val.val.1 ∈ L :=
  (group_iff L).mp ok (send_iff.mp (copied_atom.mpr x.property))

theorem raw_spec (ok : a ∈ groups L b) (p : Ref) :
    (a,p) ∈ raw C D L b ↔ ∃ x : Slot C D b a, x.val.val = p := by
  rw [raw,copies_exact,sites_iff]
  constructor
  · rintro ⟨⟨_,g⟩,w⟩
    exact ⟨⟨⟨p,g⟩,w⟩,rfl⟩
  rintro ⟨x,rfl⟩
  exact ⟨⟨local_key L ok x,x.val.property⟩,x.property⟩

def adjacent (C : Cutter) (D : Surface) (L : Finset Coord) {b : ℕ} {a : Coord} (x y : Slot C D b a) :=
  (a,x.val.val,y.val.val) ∈ arcs C D L b

theorem graph_exact (ok : a ∈ groups L b) :
    adjacent C D L (b:=b) (a:=a) = induced D.material (address C D) (interpret h) b a := by
  funext x y
  apply propext
  rw [adjacent,arcs,walls_exact,edges_iff h L,and_iff_right (local_key L ok x),
    and_iff_right (local_key L ok y)]
  exact ⟨And.left,fun e => ⟨e,x.property,y.property⟩⟩

include h in
theorem raw_arcs (a : Coord) (b : ℕ) (v w : Ref) :
    (a,v,w) ∈ arcs C D L b ↔ ∃ x y : Slot C D b a,
      x.val.val = v ∧ y.val.val = w ∧ adjacent C D L x y := by
  constructor
  · intro g
    obtain ⟨m,z,t⟩ := (walls_exact _ _ _ _ _).mp g
    obtain ⟨e,_,_⟩ := mem_filter.mp m
    have s : v.2 ∈ (voxel C D v.1).table ∧ w.2 ∈ (voxel C D w.1).table := by
      rcases mem_union.mp e with u|u
      · obtain ⟨x,y,f,r,_⟩ := positive_link h L u
        change x.val = v at f
        change y.val = w at r
        subst v w
        exact ⟨x.property,y.property⟩
      obtain ⟨⟨v',w'⟩,u,k⟩ := mem_image.mp u
      obtain ⟨x,y,f,r,_⟩ := positive_link h L u
      have fv : x.val = w := f.trans (congrArg Prod.snd k)
      have fw : y.val = v := r.trans (congrArg Prod.fst k)
      subst v w
      exact ⟨y.property,x.property⟩
    exact ⟨⟨⟨v,s.1⟩,z⟩,⟨⟨w,s.2⟩,t⟩,rfl,rfl,g⟩
  rintro ⟨x,y,rfl,rfl,g⟩
  exact g

end SmallCover.Draft.Clip
