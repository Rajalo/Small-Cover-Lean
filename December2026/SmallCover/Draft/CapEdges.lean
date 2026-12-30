import SmallCover.Draft.CapLabels

/-! Read both endpoint names directly from the boundary components of a single cut. The third coordinate of an endpoint is never chosen by a real point-location oracle. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
abbrev Ref := Coord × Key
variable {C : Cutter} {D : Surface} (h : C.ok D) (a : Coord) (i : Fin 3)
def endpoint (C : Cutter) (D : Surface) (a : Coord) (i : Fin 3)
    (r : Fin (sectionAt C D a i).n) (u : Bool) : Ref :=
  (sideAt a i u, ((sectionAt C D a i).get u).name ((sectionAt C D a i).face u r))

def denotes (D : Surface) (p : Ref) (A : Set Space) :=
  A ∈ rooms (D.material ∩ win 0 p.1) ∧ Minimum A p.2
include h in
theorem endpoint_info (r : Fin (sectionAt C D a i).n) (u : Bool) :
    ∃ A, denotes D (endpoint C D a i r u) A ∧ (sectionAt C D a i).cap r ⊆ closure A := by
  let R := sectionAt C D a i
  have g : C.ok (pair C D a i) := C.trim_valid _ _ h
  have s : R.cap r ⊆ D.material := fun _ hx =>
    (show _ ∈ D.material ∩ strip a i from (paired_caps h a i).subset (mem_iUnion.mpr ⟨r,hx⟩)).1
  obtain ⟨m,w,z⟩ := (R.get u).patch_label D.op (paired_side h a i u) (R.face u r)
    (R.connected g r).nonempty s (R.onShell g u r)
  exact ⟨_,⟨m,w⟩,z⟩

theorem strip_across {x} (g : x ∈ strip a i) : across a (next a i) x := by
  refine ⟨i,Or.inl ⟨by simp [next],by simp [next,g.1]⟩,
    fun j b => ⟨by simp [next,b],g.2 j b⟩⟩
theorem across_flip {a b : Coord} {x} (g : across a b x) : across b a x := by
  obtain ⟨j,r,e⟩ := g
  refine ⟨j,or_comm.mp r,fun l u => ?_⟩
  rw [← (e l u).1]
  exact ⟨rfl,(e l u).2⟩
theorem across_strip {a b : Coord} {x} (g : across a b x) :
    (∃ i, b = next a i ∧ x ∈ strip a i) ∨ (∃ i, a = next b i ∧ x ∈ strip b i) := by
  obtain ⟨i,r,e⟩ := g
  rcases r with ⟨l,z⟩|⟨l,z⟩
  · refine Or.inl ⟨i,funext fun j => ?_,by rw [z,← l]; push_cast; rfl,fun j u => (e j u).2⟩
    by_cases p : j = i
    · simpa [next,p] using l.symm
    simpa [next,p] using (e j p).1.symm
  refine Or.inr ⟨i,funext fun j => ?_,by rw [z,← l]; push_cast; rfl,fun j u => ?_⟩
  · by_cases p : j = i
    · simpa [next,p] using l.symm
    simpa [next,p] using (e j p).1
  rw [← (e j u).1]
  exact (e j u).2

variable {I : Type} {A : I → Set Space} {k : I → Coord} (G : Atoms D.material k A)
  {x y : I}
include G in
theorem all_rooms {v : Coord} {U : Set Space} (b : U ∈ rooms (D.material ∩ win 0 v)) :
    ∃ j, k j = v ∧ A j = U := by
  obtain ⟨p,e,rfl⟩ := b
  obtain ⟨j,f⟩ := mem_iUnion.mp (G.cover ⟨e.1,(voxel_floor e.2).2⟩)
  have eq := (voxel_floor (G.inside j f).2).1.symm.trans (voxel_floor e.2).1
  obtain ⟨_,_,w⟩ := G.component j
  rw [eq] at w
  rw [w] at f
  exact ⟨j,eq,w.trans (connectedComponentIn_eq f)⟩

def names (k : I → Coord) (A : I → Set Space) (key : I → Ref) :=
  ∀ i, (key i).1 = k i ∧ Minimum (A i) (key i).2

variable {key : I → Ref} (idc : names k A key)
include h G idc in
theorem cap_vertex (r : Fin (sectionAt C D a i).n) (u : Bool) :
    ∃ j, k j = sideAt a i u ∧ key j = endpoint C D a i r u ∧
      (sectionAt C D a i).cap r ⊆ closure (A j) := by
  obtain ⟨U,⟨v,g⟩,p⟩ := endpoint_info h a i r u
  obtain ⟨j,e,rfl⟩ := all_rooms G v
  exact ⟨j,e,Prod.ext ((idc j).1.trans e) (min_unique (idc j).2 g),p⟩

include h G idc in
theorem cap_edge (r : Fin (sectionAt C D a i).n) :
    ∃ x y, key x = endpoint C D a i r false ∧ key y = endpoint C D a i r true ∧
      faceEdge D.material k A x y := by
  obtain ⟨x,gx,hx,sx⟩ := cap_vertex h a i G idc r false
  obtain ⟨y,gy,hy,sy⟩ := cap_vertex h a i G idc r true
  obtain ⟨z,hz⟩ := ((sectionAt C D a i).connected (C.trim_valid _ _ h) r).nonempty
  have m := (paired_caps h a i).subset (mem_iUnion.mpr ⟨r,hz⟩)
  obtain ⟨d,p,u⟩ := Metric.isOpen_iff.mp D.op _ m.1
  refine ⟨x,y,hx,hy,z,?_,sx hz,sy hz,d,p,u,G.fill (sx hz) p u,G.fill (sy hz) p u⟩
  rw [gx,gy]
  exact strip_across a i m.2

end SmallCover.Draft.Clip
