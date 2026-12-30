import SmallCover.Draft.VoxelNames

/-! Build the voxel and wall tables locally from grid addresses. All patches are output on the three forward faces. Reversed copies avoid choosing an orientation during graph traversal. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Finset
variable {C : Cutter} {D : Surface} (h : C.ok D)
def sites (C : Cutter) (D : Surface) (L : Finset Coord) :=
  L.biUnion fun a => ((voxel C D a).table).image fun k => (a,k)
def links (C : Cutter) (D : Surface) (a : Coord) (i : Fin 3) :=
  (univ : Finset (Fin (sectionAt C D a i).n)).image fun r =>
    (endpoint C D a i r false,endpoint C D a i r true)
def outgoing (C : Cutter) (D : Surface) (a : Coord) :=
  univ.biUnion fun i => links C D a i
def patches (C : Cutter) (D : Surface) (L : Finset Coord) :=
  L.biUnion fun a => outgoing C D a
def edges (C : Cutter) (D : Surface) (L : Finset Coord) :=
  let P := patches C D L
  (P ∪ P.image Prod.swap).filter fun e => e.1.1 ∈ L ∧ e.2.1 ∈ L

variable (L : Finset Coord)
theorem sites_iff (p : Ref) :
    p ∈ sites C D L ↔ p.1 ∈ L ∧ p.2 ∈ (voxel C D p.1).table := by
  rcases p with ⟨a,v⟩
  simp [sites]

include h in
theorem sites_size : (sites C D L).card ≤ L.card*(5*(C.growth*D.n)) := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using sum_le_sum (s:=L)
    (fun a _ => (card_image_le (f:=fun k => (a,k))).trans (voxel_table h a).1)

include h in
theorem links_size (a : Coord) (i : Fin 3) :
    (links C D a i).card ≤ C.growth*D.n := by
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fin]
  exact (C.one_step D (boxCuts a (upper (next a i))) h le_rfl (seam a i)).1

include h in
theorem patches_size : (patches C D L).card ≤ L.card*(3*(C.growth*D.n)) := by
  have b (a : Coord) : (outgoing C D a).card ≤ 3*(C.growth*D.n) := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (fun i _ => links_size h a i)
  apply card_biUnion_le.trans
  simpa using sum_le_sum (s:=L) (fun a _ => b a)

include h in
theorem edges_size : (edges C D L).card ≤ L.card*(6*(C.growth*D.n)) := by
  apply (card_filter_le _ _).trans
  apply (card_union_le _ _).trans
  apply (Nat.add_le_add (patches_size h L) (card_image_le.trans (patches_size h L))).trans
  exact le_of_eq (by ring)

theorem positive_link {p : Ref × Ref} (g : p ∈ patches C D L) :
    ∃ x y : Vertex C D, x.val = p.1 ∧ y.val = p.2 ∧
      faceEdge D.material (address C D) (interpret h) x y := by
  obtain ⟨a,_,g⟩ := mem_biUnion.mp g
  obtain ⟨i,_,g⟩ := mem_biUnion.mp g
  obtain ⟨r,_,rfl⟩ := mem_image.mp g
  exact cap_tables h a i r

theorem flip_edge {x y : Vertex C D}
    (e : faceEdge D.material (address C D) (interpret h) x y) :
    faceEdge D.material (address C D) (interpret h) y x := by
  obtain ⟨z,a,l,r,d,p,u,v,w⟩ := e
  exact ⟨z,across_flip a,r,l,d,p,u,w,v⟩

theorem link_exists {x y : Vertex C D} (g : x.val.1 ∈ L) (i : Fin 3)
    (k : y.val.1 = next x.val.1 i) {z : Space} (hm : z ∈ D.material)
    (p : z ∈ strip x.val.1 i) (l : z ∈ closure (interpret h x)) (r : z ∈ closure (interpret h y)) :
    (x.val,y.val) ∈ patches C D L := by
  obtain ⟨j,e,f⟩ := strip_complete h x.val.1 i x y rfl k hm p l r
  exact mem_biUnion.mpr ⟨_,g,mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr
    ⟨j,mem_univ _,Prod.ext e.symm f.symm⟩⟩⟩

theorem edges_iff (x y : Vertex C D) :
    (x.val,y.val) ∈ edges C D L ↔ x.val.1 ∈ L ∧ y.val.1 ∈ L ∧
      faceEdge D.material (address C D) (interpret h) x y := by
  constructor
  · intro g
    obtain ⟨g,l,r⟩ := mem_filter.mp g
    refine ⟨l,r,?_⟩
    rcases mem_union.mp g with w|w
    · obtain ⟨u,v,a,b,e⟩ := positive_link h L w
      rwa [← show u = x from Subtype.ext a,← show v = y from Subtype.ext b]
    obtain ⟨⟨p,q⟩,g,e⟩ := mem_image.mp w
    obtain ⟨u,v,a,b,f⟩ := positive_link h L g
    have m : u = y := Subtype.ext (a.trans (congrArg Prod.snd e))
    have n : v = x := Subtype.ext (b.trans (congrArg Prod.fst e))
    rw [← m,← n]
    exact flip_edge h f
  rintro ⟨l,r,z,t,g,b,d,p,s,_,_⟩
  refine mem_filter.mpr ⟨mem_union.mpr ?_,l,r⟩
  have w := s (Metric.mem_ball_self p)
  rcases across_strip t with ⟨i,k,a⟩|⟨i,k,a⟩
  · exact Or.inl (link_exists h L l i k w a g b)
  exact Or.inr (mem_image.mpr ⟨_,link_exists h L r i k w a b g,rfl⟩)

end SmallCover.Draft.Clip
