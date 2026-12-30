import SmallCover.Draft.WallTables

/-! Group by placement, label each connected component by its smallest vertex, and invert the incidence records. Labels are invariant under changes in the list of supplied voxels. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Finset Relation
abbrev Label := (ℤ ×ₗ ℤ ×ₗ ℤ) ×ₗ Key
def rank (x : Ref) : Label := toLex (toLex (x.1 0,toLex (x.1 1,x.1 2)),x.2)
theorem rank_inj : Function.Injective rank := by
  intro x y e
  have z := toLex.injective e
  have w := toLex.injective (congrArg Prod.fst z)
  have t := toLex.injective (congrArg Prod.snd w)
  have t2 := congrArg Prod.snd z
  refine Prod.ext (funext fun i => ?_) t2
  fin_cases i
  · exact congrArg Prod.fst w
  · exact congrArg Prod.fst t
  exact congrArg Prod.snd t

variable {C : Cutter} {D : Surface} (h : C.ok D)
  {a : Coord} {b : ℕ} {L R : Finset Coord}
def atomRank (x : Slot C D b a) := rank x.val.val
theorem atomRank_inj : Function.Injective (atomRank (C:=C) (D:=D) (b:=b) (a:=a)) :=
  fun _ _ e => Subtype.ext (Subtype.ext (rank_inj e))
variable [Fintype (Vertex C D)]
def component (L : Finset Coord) (x : Slot C D b a) :=
  univ.filter fun y => ReflTransGen (adjacent C D L) x y
theorem self_component (L : Finset Coord) (x : Slot C D b a) : x ∈ component L x :=
  mem_filter.mpr ⟨mem_univ _,.refl⟩
def leader (L : Finset Coord) (x : Slot C D b a) :=
  (component L x).inf' ⟨x,self_component L x⟩ atomRank

omit [Fintype (Vertex C D)] in
include h in
theorem reciprocal (ok : a ∈ groups L b) {x y : Slot C D b a}
    (p : ReflTransGen (adjacent C D L) x y) : ReflTransGen (adjacent C D L) y x := by
  rw [graph_exact h L ok] at p ⊢
  induction p with
  | refl => exact .refl
  | tail _ g ih => exact .head (flip_edge h g) ih

include h in
theorem leader_iff (ok : a ∈ groups L b) (x y : Slot C D b a) :
    leader L x = leader L y ↔ ReflTransGen (adjacent C D L) x y := by
  constructor
  · intro g
    obtain ⟨u,hu,f⟩ := Finset.exists_mem_eq_inf' (show (component L x).Nonempty from
      ⟨x,self_component L x⟩) atomRank
    obtain ⟨v,hv,e⟩ := Finset.exists_mem_eq_inf' (show (component L y).Nonempty from
      ⟨y,self_component L y⟩) atomRank
    have eq : u = v := atomRank_inj ((f.symm.trans g).trans e)
    subst v
    exact (mem_filter.mp hu).2.trans (reciprocal h ok (mem_filter.mp hv).2)
  intro p
  have z : component L x = component L y := by
    ext j
    simp only [component,mem_filter,mem_univ,true_and]
    exact ⟨fun u => (reciprocal h ok p).trans u,fun u => p.trans u⟩
  unfold leader
  congr 1

include h in
theorem leader_stable (l : a ∈ groups L b) (r : a ∈ groups R b) (x : Slot C D b a) :
    leader L x = leader R x := by
  have g : component L x = component R x := by
    unfold component
    rw [graph_exact h L l,graph_exact h R r]
  unfold leader
  congr 1

theorem label_incidence (ok : a ∈ groups L b) (x y : Slot C D b a) :
    leader L x = leader L y ↔ interpret h y.val ⊆
      graphPiece D.material (address C D) (interpret h) b a x := by
  rw [leader_iff h ok,graph_exact h L ok]
  exact (candidate_incidence (reconstructed h) D.op x y).symm

theorem label_candidates {P : Set Space} (p : D.material = interior P) (a : Coord) (b : ℕ) :
    Set.range (graphPiece D.material (address C D) (interpret h) b a) =
      {U | ∃ x ∈ interior P ∩ win b a, U = Grid.region P b a x} := by
  have H := reconstructed h
  rw [p] at H ⊢
  exact window_candidates H b a

end SmallCover.Draft.Clip
