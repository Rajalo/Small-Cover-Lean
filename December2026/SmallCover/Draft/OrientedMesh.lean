import SmallCover.Draft.ShellKeys
import SmallCover.Draft.MomentVolume

/-! Interface to oriented closed PL meshes in three dimensions. Separate shell and collar data from the integer identifiers and the reconstruction of material components. Only single-surface separation, a bicollar and the signed divergence identity are external. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

open Grid Stars Set
abbrev Facet := Space × Space × Space
def signed (f : Facet) := vol 0 f.1 f.2.1 f.2.2
structure Surface where
  material : Set Space
  op : IsOpen material
  n : ℕ
  count : ℕ
  C : Collars (Fin count)
  side : ∀ s, (C.inn s ∪ C.out s)ᶜ = frontier (C.inn s)
  walls : (⋃ s, frontier (C.inn s)) = frontier material
  co : ∀ s, IsCompact (closure (C.inn s))
  exterior : C.base ∉ material
  panels : ∀ s, Panels (frontier (C.inn s))
  faces : Fin count → List Facet
  linear : count + (∑ s, ((panels s).verts.card+(faces s).length)) ≤ 5*n
  volume : ∀ s, ∃ v : ℝ, 0 < v ∧ ((faces s).map signed).sum =
    if (C.band s ∩ C.inn s ∩ material).Nonempty then v else -v

namespace Surface
variable (D : Surface)
abbrev Id (D : Surface) := Fin D.count
def plus (j : D.Id) := 0 < ((D.faces j).map signed).sum
def name (j : D.Id) := first (D.panels j)
def part (j : D.Id) := (D.C.inner j).val
def table := (Finset.univ.filter D.plus).image D.name

theorem face_bound : D.count ≤ 5*D.n := (Nat.le_add_right _ _).trans D.linear
theorem table_size : D.table.card ≤ 5*D.n := by
  apply Finset.card_image_le.trans
  apply (Finset.card_filter_le _ _).trans
  simpa [Id] using D.face_bound

theorem volume_sign (j : D.Id) :
    D.plus j ↔ (D.C.band j ∩ D.C.inn j ∩ D.material).Nonempty := by
  obtain ⟨v,h,e⟩ := D.volume j
  rw [plus,e]
  split
  · rename_i p; exact iff_of_true h p
  rename_i p; exact iff_of_false (by linarith) p

theorem free_eq : D.C.free = D.material ∪ (closure D.material)ᶜ := by
  have z : D.C.freeᶜ = frontier D.material := by
    rw [Collars.free,compl_iInter,← D.walls]
    exact iUnion_congr D.side
  rw [← compl_compl D.C.free,z,D.op.frontier_eq,diff_eq,compl_inter,compl_compl,union_comm]

theorem parts : BijOn D.part {i | D.plus i} (rooms D.material) :=
  D.C.shell_atoms D.op D.free_eq D.exterior D.plus D.volume_sign

theorem name_min (i : D.Id) : Minimum (D.part i) (D.name i) :=
  D.C.first_min i (D.panels i) (D.co i)
theorem name_injective : Function.Injective D.name := D.C.first_inj D.panels

theorem name_exact {v : Key} :
    v ∈ D.table ↔ ∃ A ∈ rooms D.material, Minimum A v := by
  constructor
  · intro a
    obtain ⟨i,b,rfl⟩ := Finset.mem_image.mp a
    exact ⟨_,D.parts.mapsTo (Finset.mem_filter.mp b).2,D.name_min i⟩
  rintro ⟨A,g,h⟩
  obtain ⟨i,p,rfl⟩ := D.parts.surjOn g
  exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p⟩,
    min_unique (D.name_min i) h⟩

theorem no_collision {A B : Set Space} {v : Key}
    (a : A ∈ rooms D.material) (b : B ∈ rooms D.material)
    (h : Minimum A v) (g : Minimum B v) : A = B := by
  obtain ⟨i,_,rfl⟩ := D.parts.surjOn a
  obtain ⟨j,_,rfl⟩ := D.parts.surjOn b
  exact congrArg D.part (D.name_injective
    ((min_unique (D.name_min i) h).trans (min_unique (D.name_min j) g).symm))
end Surface

end SmallCover.Draft.Clip
