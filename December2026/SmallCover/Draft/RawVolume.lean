import SmallCover.Draft.RawBands
import SmallCover.Draft.CapOpen

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable {i : Id M L}
abbrev Band (M : Set Space) (L : List Facet) (i : Id M L) := Sides (skin M L i) (cell M L i)
variable (S : Sheet M L) (B : Band M L i)
include S B

theorem no_wall {x} (a : x ∈ B.band) (b : x ∈ B.inn ∪ B.out) : x ∉ frontier M := by
  intro h
  have e := unique_wall S i ⟨B.narrow a,h⟩
  rw [← B.wall] at e
  exact e b

theorem on_side {U} (sub : U ⊆ B.inn ∪ B.out) (c : IsConnected (B.band ∩ U))
    (met : (B.band ∩ U ∩ M).Nonempty) : B.band ∩ U ⊆ M := by
  obtain ⟨x,u,m⟩ := met
  intro y v
  have z := Ray.same_side (P:=M) c.isPreconnected
    (fun _ h => no_wall S B h.1 (sub h.2)) u v
  rw [S.op.interior_eq] at z
  exact z.mp m

omit B in
theorem wall_frontier : skin M L i ⊆ frontier M := by
  rw [← walls S]
  exact subset_iUnion _ i

theorem in_union {x} (u : x ∈ M) : x ∈ B.inn ∪ B.out := by
  by_contra t
  have hx := wall_frontier S (i:=i) (show x ∈ skin M L i from B.wall.subset t)
  rw [S.op.frontier_eq] at hx
  exact hx.2 u

theorem which : ∀ x ∈ B.band, x ∈ M ↔
    x ∈ (if (B.band ∩ B.inn ∩ M).Nonempty then B.inn else B.out) := by
  obtain ⟨z,k⟩ := (joined S i).nonempty
  have w := wall_frontier S (i:=i) k
  rw [S.op.frontier_eq] at w
  split
  · rename_i h
    have g := on_side S B subset_union_left B.twoIn h
    intro x a
    refine ⟨fun m => (in_union S B m).resolve_right (fun t => ?_),fun b => g ⟨a,b⟩⟩
    have j := on_side S B subset_union_right B.twoOut ⟨x,⟨a,t⟩,m⟩
    apply w.2
    apply S.solid.subset
    refine interior_maximal ?_ B.wide (B.surrounds k)
    intro y b
    by_cases l : y ∈ B.inn ∪ B.out
    · exact subset_closure (l.elim (fun c => g ⟨b,c⟩) (fun c => j ⟨b,c⟩))
    exact (wall_frontier S (i:=i) (B.wall.subset l)).1
  rename_i h
  obtain ⟨y,b,m⟩ := mem_closure_iff.mp w.1 _ B.wide (B.surrounds k)
  have v : ∀ x ∈ B.band, x ∈ M → x ∈ B.out := fun x a u =>
    (in_union S B u).resolve_left (fun r => h ⟨x,⟨a,r⟩,u⟩)
  have g := on_side S B subset_union_right B.twoOut ⟨y,⟨b,v _ b m⟩,m⟩
  exact fun x a => ⟨v _ a,fun r => g ⟨a,r⟩⟩

theorem oriented {f} (h : f ∈ rows M L i) :
    outside (if (B.band ∩ B.inn ∩ M).Nonempty then B.inn else B.out) f := by
  intro a b c d e p r
  have x := heart_inside f (show a • f.1 + b • f.2.1 + c • f.2.2 ∈ heart f from
    ⟨a,b,c,d,e,p,r,rfl⟩)
  have t := (same S (row.mp h).1 x).1
  rw [(row.mp h).2] at t
  filter_upwards [S.outward f (row.mp h).1 a b c d e p r,B.wide.mem_nhds (B.surrounds t)]
    with y w v
  exact (which S B y v).symm.trans w

omit S B
/-- Single-shell signed divergence formula, in the two possible orientations.
Only the sign of six times the enclosed volume is needed. -/
def Divergence := ∀ (X Y : Set Space) (F : List Facet) (positive : Prop),
  IsOpen X → IsOpen Y → X.Nonempty → IsCompact (closure X) →
  Disjoint X Y → (X ∪ Y)ᶜ = frontier X → frontier Y = frontier X →
  frontier X = ⋃ f ∈ F, panel f → F.Pairwise meets →
  (∀ f ∈ F, ∃ x, vol f.1 f.2.1 f.2.2 x ≠ 0) →
  (∀ f ∈ F, outside (if positive then X else Y) f) →
  ∃ v : ℝ, 0 < v ∧ (F.map signed).sum = if positive then v else -v

include S B in
theorem volume (D : Divergence) : ∃ v : ℝ, 0 < v ∧ ((rows M L i).map signed).sum =
    if (B.band ∩ B.inn ∩ M).Nonempty then v else -v := by
  have u := B.twoIn.nonempty
  exact D B.inn B.out (rows M L i) _ B.inside B.outside (u.mono inter_subset_right)
    B.bounded B.apart (B.wall.trans B.rim.symm) (B.outer.trans B.rim.symm)
    (B.rim.trans (partition S i)) (S.shared.sublist List.filter_sublist)
    (fun f l => S.proper f (row.mp l).1) (fun _ l => oriented S B l)

end SmallCover.Draft.Clip.Position.Raw

