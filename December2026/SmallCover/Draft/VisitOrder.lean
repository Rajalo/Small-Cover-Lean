import SmallCover.Draft.PrefixSlice
import SmallCover.Draft.NestedStream

/-! Compute lexicographic block successors with no occupancy oracle. Two streams need at most three one-axis successor calls and the third level at most seven. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip
set_option maxHeartbeats 2200000

namespace Cursor
open Grid Stars
abbrev Triple := ℤ ×ₗ ℤ ×ₗ ℤ
def pack (v : Block) : Triple := toLex (v 0,toLex (v 1,v 2))
def unpack (w : Triple) : Block := ![(ofLex w).1,(ofLex (ofLex w).2).1,(ofLex (ofLex w).2).2]
theorem unpack_pack (v) : unpack (pack v) = v := by funext j; fin_cases j <;> rfl
theorem pack_unpack (v) : pack (unpack v) = v := rfl
theorem pack_inj : Function.Injective pack := Function.LeftInverse.injective unpack_pack

def two (C : Cutter) (D : Surface) (b : ℕ) :=
  advance (axis b D 1) (fun y => axis b (slab C D b 1 y) 2)
def three (C : Cutter) (D : Surface) (b : ℕ) :=
  advance (axis b D 0) (fun x => two C (slab C D b 0 x) b)
variable {C : Cutter} {D : Surface} {b : ℕ}

theorem two_spec (h : C.ok D) (p : 0 < b) (q) :
    Correct (pair fun y z => (slice (slice D.material b 1 y) b 2 z).Nonempty)
      q (two C D b q) := by
  apply advance_spec _ (axis_spec p D 1)
  · intro y r
    have a := axis_spec p (slab C D b 1 y) 2 r
    rwa [slab_set h p] at a
  intro y
  exact slice_child p (slice_open D.op _ _ _) _

theorem three_spec (h : C.ok D) (p : 0 < b) (q) :
    Correct (fun w => (leaf D.material b (unpack w)).Nonempty)
      q (three C D b q) := by
  change Correct (pair fun x => pair fun y z =>
    (slice (slice (slice D.material b 0 x) b 1 y) b 2 z).Nonempty) _ _
  apply advance_spec _ (axis_spec p D 0)
  · intro x r
    have a := two_spec (slab_ok h b 0 x) p r
    rwa [slab_set h p] at a
  intro x
  have e := slice_child p (slice_open D.op b 0 x) 1
  have g (y) := slice_child p (slice_open (slice_open D.op b 0 x) b 1 y) 2
  rw [e]
  constructor
  · rintro ⟨y,m⟩
    obtain ⟨z,r⟩ := (g y).mp m
    exact ⟨toLex (y,z),r⟩
  rintro ⟨w,m⟩
  exact ⟨_,(g (ofLex w).1).mpr ⟨(ofLex w).2,m⟩⟩

variable {I : Type} [Fintype I] {P : Set Space} {k : I → Coord} {A : I → Set Space}
  (G : Atoms (interior P) k A)
include G in
theorem block_next (h : C.ok D) (hd : D.material = interior P) (p : 0 < b) (q) :
    Correct (fun w => w ∈ (activeBlocks b k).image pack) q (three C D b q) := by
  have e : (fun w => w ∈ (activeBlocks b k).image pack) =
      (fun w => (leaf D.material b (unpack w)).Nonempty) := by
    funext w
    rw [hd,← G.stream_exact p]
    apply propext
    constructor
    · intro m
      obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
      rwa [unpack_pack]
    exact fun r => Finset.mem_image.mpr ⟨_,r,pack_unpack _⟩
  rw [e]; exact three_spec h p q
end Cursor

end SmallCover.Draft.Clip
