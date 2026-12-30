import SmallCover.Draft.FanProper
import SmallCover.Draft.FanCover

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Fans
set_option maxHeartbeats 2000000

open Set Grid Events
variable {J : Type} {D : Atlas J} {a b c d x y z : Space}

variable {P S : Set Space}
def wanted (D : Atlas J) (S P : Set Space) (p : Triple) :=
  Flag D S (pt (p 0)) (pt (p 1)) (pt (p 2)) ∧ pt (p 0) ∈ frontier P

theorem vertex_range (p : Triple) :
    (range fun i j => (p i j:ℝ)) = {pt (p 0),pt (p 1),pt (p 2)} := by
  ext x
  simp only [mem_range,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    exact .inr (.inr rfl)
  rintro (rfl|rfl|rfl)
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  exact ⟨2,rfl⟩

theorem meet {p q : Triple} (inj : InjOn (key D) S)
    (g : wanted D S P p) (f : wanted D S P q) (ne : p ≠ q) :
    Complex3.commonFaces p q ∧ faceSet p ≠ faceSet q := by
  rw [Complex3.commonFaces,vertex_range,vertex_range,face_hull,face_hull]
  refine ⟨common inj g.1 f.1, fun e => ne ?_⟩
  obtain ⟨h,i,j⟩ := ordered inj g.1 f.1 e
  funext l
  fin_cases l
  · exact pt_inj h
  · exact pt_inj i
  exact pt_inj j

variable [Finite J]
theorem mesh (s : Samples D S) (fin : S.Finite) (rat : S ⊆ range pt)
    (h : marked D P) (cp : IsCompact P) (reg : closure (interior P) = P)
    (L : List Triple) (nd : L.Nodup) (out : ∀ p, p ∈ L ↔ wanted D S P p) :
    Complex3.MeshOf L P := by
  refine ⟨reg,?_,?_,?_⟩
  · intro x
    constructor
    · intro m
      let U := ⋃ p ∈ (↑L.toFinset : Set Triple), faceSet p
      have cl : IsClosed U := L.toFinset.finite_toSet.isClosed_biUnion (fun p _ => face_closed p)
      have mx : x ∈ U := by
        by_contra miss
        obtain ⟨y,g,hy,av⟩ := dense_rim fin reg m cl.isOpen_compl miss
        obtain ⟨a,b,c,f,v,r⟩ := generic_point s h cp hy av
        obtain ⟨i,rfl⟩ := rat f.top
        obtain ⟨j,rfl⟩ := rat f.mid
        obtain ⟨k,rfl⟩ := rat f.bot
        let p : Triple := ![i,j,k]
        have l : p ∈ L := (out p).mpr ⟨f,v⟩
        apply g
        exact mem_iUnion₂.mpr ⟨p,List.mem_toFinset.mpr l,by rw [face_hull];exact r⟩
      obtain ⟨p,l,g⟩ := mem_iUnion₂.mp mx
      exact ⟨p,List.mem_toFinset.mp l,g⟩
    rintro ⟨p,l,v⟩
    obtain ⟨f,m⟩ := (out p).mp l
    rw [face_hull] at v
    apply (h.front cp.isClosed).descend isClosed_frontier m
    apply closer.mp
    have subset : ({pt (p 0),pt (p 1),pt (p 2)} : Set Space) ⊆ closure (cell D (pt (p 0))) :=
      fun _ k => closer.mpr (f.lead k)
    exact convexHull_min subset (affineCell_convex _ _ _).closure v
  · intro p l
    have f := ((out p).mp l).1
    exact proper p f.fst f.snd
  exact List.Pairwise.imp_of_mem (fun {p q} hp hq ne =>
    meet s.unique ((out p).mp hp) ((out q).mp hq) ne) nd

end SmallCover.Draft.Stars.Fans
