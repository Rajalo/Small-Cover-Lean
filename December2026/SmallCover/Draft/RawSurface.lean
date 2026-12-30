import SmallCover.Draft.RawVolume
import SmallCover.Draft.HalfClip

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position.Raw
set_option maxHeartbeats 2000000

open Set Grid Events
open Filter Topology Stars
variable {M : Set Space} {L : List Facet} {f g : Facet}

variable (J : Separation) (D : Divergence) (S : Sheet M L)
include J S in
theorem far : ∃ x, x ∉ M ∧ ∀ i : Id M L, x ∈ (pair J S i).out := by
  have v := (S.compact.union (isCompact_iUnion fun i => (pair J S i).bounded)).ne_univ
  obtain ⟨x,h⟩ := not_forall.mp (mt eq_univ_of_forall v)
  refine ⟨x, fun m => h (Or.inl (subset_closure m)), fun i => ?_⟩
  let B := pair J S i
  have no : x ∉ closure B.inn := fun m => h (Or.inr (mem_iUnion.mpr ⟨i,m⟩))
  have n : x ∉ (B.inn ∪ B.out)ᶜ := by
    rw [B.wall,← B.rim]
    exact fun t => no t.1
  exact (not_not.mp n).resolve_left (fun m => no (subset_closure m))

def collars : Collars (Id M L) where
  inn i := (pair J S i).inn
  out i := (pair J S i).out
  band i := (pair J S i).band
  inside i := (pair J S i).inside
  outside i := (pair J S i).outside
  apart i := (pair J S i).apart
  surrounds i := (pair J S i).wall.subset.trans (pair J S i).surrounds
  wide i := (pair J S i).wide
  joined i := (pair J S i).joined
  separate i j n := (apart n).mono (pair J S i).narrow (pair J S j).narrow
  twoIn i := (pair J S i).twoIn
  twoOut i := (pair J S i).twoOut
  base := (far J S).choose
  farSide := (far J S).choose_spec.2

def build (D : Divergence) : Surface where
  material := M
  op := S.op
  n := L.length
  count := (tags M L).card
  C := collars J S
  side i := (pair J S i).wall.trans (pair J S i).rim.symm
  walls := (iUnion_congr fun i => (pair J S i).rim).trans (walls S)
  co i := (pair J S i).bounded
  exterior := (far J S).choose_spec.1
  panels i := panels S i (pair J S i).rim
  faces := rows M L
  linear := linear S
  volume i := volume S (pair J S i) D

theorem correct : Embedded (build J S D) := by
  have r : (faceList (build J S D)).Perm L := regroup S
  exact ⟨S.compact,S.solid,r.length_eq.le.trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)),fun _ => exactly _,
    fun i => (pair J S i).rim.trans (partition S i),
    fun f m => S.proper f (r.mem_iff.mp m),
    S.shared.perm r.symm (fun h => symm h),
    fun f m => S.outward f (r.mem_iff.mp m),S.localChart⟩

theorem flatten {V : Surface} (e : Embedded V) : Sheet V.material (faceList V) := by
  refine ⟨V.op,e.compact,e.solid,e.flat,?_,e.proper,e.shared,e.outward⟩
  rw [← V.walls]
  ext x
  simp_rw [e.mesh]
  simp only [mem_iUnion,exists_prop]
  constructor
  · rintro ⟨s,f,t,h⟩
    exact ⟨f,Marked.listed t,h⟩
  rintro ⟨f,t,h⟩
  obtain ⟨i,a⟩ := owner t
  exact ⟨i,f,a,h⟩

end SmallCover.Draft.Clip.Position.Raw
