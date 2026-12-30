import SmallCover.Draft.FanProgram

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars.Transfer
set_option maxHeartbeats 2000000

open Set Grid Events

open Fans
/-- Finite Boolean combinations of affine comparisons, including Boolean
combinations with strict inequalities for open material. -/
def LinearRegion (P : Set Space) :=
  ∃ (J : Type) (_ : Finite J) (D : Atlas J), marked D P

variable {P Q U : Set Space} {l : ℝ} {K : Set Space}
theorem LinearRegion.inter (p : LinearRegion P) (q : LinearRegion Q) :
    LinearRegion (P ∩ Q) := by
  obtain ⟨I,fi,D,h⟩ := p
  obtain ⟨J,fj,E,k⟩ := q
  let C : Atlas (I ⊕ J) := ⟨Sum.elim D.f E.f,Sum.elim D.b E.b⟩
  refine ⟨_,inferInstance,C,fun a b g => and_congr (h a b ?_) (k a b ?_)⟩
  · exact funext fun i => congrFun g (.inl i)
  exact funext fun i => congrFun g (.inr i)
theorem LinearRegion.compl (p : LinearRegion P) : LinearRegion Pᶜ := by
  obtain ⟨I,f,D,h⟩ := p
  exact ⟨I,f,D,h.outside⟩
theorem LinearRegion.close (p : LinearRegion P) : LinearRegion (closure P) := by
  obtain ⟨I,f,D,h⟩ := p
  have one (a b : Space) (e : key D a = key D b) (g : a ∈ closure P) : b ∈ closure P := by
    obtain ⟨z,m,w⟩ := outer D g
    have l : cell D z ⊆ P := fun y hy => (h y z (inside.mp hy)).mpr m
    apply closure_mono l
    rw [closer,down,← e];exact w
  exact ⟨I,f,D,fun a b e => ⟨one a b e,one b a e.symm⟩⟩
theorem LinearRegion.openPart (p : LinearRegion P) : LinearRegion (interior P) := by
  simpa [closure_compl] using p.compl.close.compl
theorem LinearRegion.component (p : LinearRegion P) (a : Space) :
    LinearRegion (connectedComponentIn P a) := by
  obtain ⟨I,f,D,h⟩ := p
  have one (x y) (e : key D x = key D y) (g : x ∈ connectedComponentIn P a) :
      y ∈ connectedComponentIn P a := by
    have l : cell D x ⊆ P :=
      fun z hz => (h z x (inside.mp hz)).mpr (connectedComponentIn_subset _ _ g)
    rw [connectedComponentIn_eq g]
    exact (affineCell_preconnected _ _ _).subset_connectedComponentIn (here D x) l
      (inside.mpr e.symm)
  exact ⟨I,f,D,fun x y e => ⟨one _ _ e,one _ _ e.symm⟩⟩
theorem box_linear (a : Space) (s : ℝ) : LinearRegion (box a s) := by
  let R : Atlas (Fin 3 × Bool) :=
    ⟨fun i => ContinuousLinearMap.proj i.1,fun i => if i.2 then -(a i.1+s) else -a i.1⟩
  have one (x y : Space) (e : key R x = key R y) (h : x ∈ box a s) : y ∈ box a s := by
    intro i
    have move (v : Bool) (z : AffineSign) (k : z.weak (val R x (i,v))) :
        z.weak (val R y (i,v)) := by
      have h1 := here R x (i,v)
      rw [e] at h1
      exact z.weak_transfer _ h1 (here R y (i,v)) k
    constructor
    · have m := move false .positive (by simp [val,R,affineValue,AffineSign.weak, (h i).1])
      simpa [val,R,affineValue,AffineSign.weak] using m
    have m := move true .negative (by change x i + -(a i+s) ≤ 0; linarith [(h i).2])
    change y i + -(a i+s) ≤ 0 at m
    linarith
  exact ⟨_,inferInstance,R,fun x y e => ⟨one x y e,one y x e.symm⟩⟩

def PolyJob (P : Set Space) (s : ℝ) (K : Set Space) :=
  ∃ (a : Space) (U : Set Space), LinearRegion U ∧ IsOpen U ∧ IsConnected U ∧
    U ⊆ interior P ∧ U ⊆ box a s ∧ K = closure U
def PolyJobs (P : Set Space) (s : ℝ) (n : ℕ) :=
  ∃ O : Finset (Set Space), O.card ≤ n ∧ (∀ K ∈ O, PolyJob P s K) ∧ P ⊆ covered O

theorem complete (p : LinearRegion P) (g : Good P l K) :
    ∃ L, K ⊆ L ∧ PolyJob P l L := by
  obtain ⟨a,V,op,c,v,b,rfl⟩ := g
  obtain ⟨x,xv⟩ := c.nonempty
  let W := interior (P ∩ box a l)
  have inc : V ⊆ W := interior_maximal (subset_inter (v.trans interior_subset) b) op
  let C := connectedComponentIn W x
  have sub := connectedComponentIn_subset W x
  exact ⟨closure C,closure_mono (c.isPreconnected.subset_connectedComponentIn xv inc),
    a,C,(p.inter (box_linear a l)).openPart.component x,isOpen_interior.connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr (inc xv),sub.trans (interior_mono inter_subset_left),
    sub.trans (interior_subset.trans inter_subset_right),rfl⟩

theorem same_budget (p : LinearRegion P) (l : ℝ) (n : ℕ) :
    Jobs P P l n ↔ PolyJobs P l n := by
  constructor
  · rintro ⟨O,u,h,g⟩
    choose f m k using fun z : ↥O => complete p (h _ z.property)
    refine ⟨O.attach.image f,Finset.card_image_le.trans (by simpa using u),?_,?_⟩
    · intro L hl
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hl
      exact k i
    intro x hx
    obtain ⟨K,w,b⟩ := mem_iUnion₂.mp (g hx)
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem f (Finset.mem_attach _ ⟨K,w⟩),m ⟨K,w⟩ b⟩
  rintro ⟨O,u,h,g⟩
  refine ⟨O,u,fun L w => ?_,g⟩
  obtain ⟨a,U,_,f⟩ := h L w
  exact ⟨a,U,f⟩

end SmallCover.Draft.Stars.Transfer

