import SmallCover.Draft.PanelEnds

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000

open Set Grid Stars Stars.Fans
set_option maxRecDepth 3000

open Scheme
variable {J : Type} [Fintype J] {U P : Set Space} {a c : Coord} {b : ℕ}

open Clip Clip.Cursor

namespace View
variable (V : View J)
def intervals (b : ℕ) (d : Fin 3) := Finset.univ.image fun g : V.Part =>
  (⌊V.lowEnd g d/(b:ℝ)⌋,⌈V.highEnd g d/(b:ℝ)⌉)
def axis (b : ℕ) (d : Fin 3) := jump (V.intervals b d)
def two (b : ℕ) :=
  advance (V.axis b 1) fun y => (V.slab b 1 y).axis b 2
def nextBlock (b : ℕ) :=
  advance (V.axis b 0) fun x => (V.slab b 0 x).two b

theorem intervals_size (b d) : (V.intervals b d).card ≤ 4*(2*Fintype.card J+1)^3 :=
  Finset.card_image_le.trans ((Finset.card_univ).trans_le V.size)
variable {V}

theorem describes.intervals (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U))
    (p : 0 < b) (d : Fin 3) (k : ℤ) :
    (slice U b d k).Nonempty ↔ ∃ t ∈ V.intervals b d, t.1 ≤ k ∧ k < t.2 := by
  have g (i) := slice_range p (h.ends op bd i d).1 (h.ends op bd i d).2 k
  constructor
  · rintro ⟨x,hx,a⟩
    obtain ⟨i,hi⟩ := h.locate hx
    exact ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ i),
      Finset.mem_Ico.mp ((g i).mp ⟨x,hi,a⟩)⟩
  rintro ⟨t,m,w⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
  obtain ⟨x,hx,a⟩ := (g i).mpr (Finset.mem_Ico.mpr w)
  obtain ⟨y,_,e⟩ := h.parts i
  rw [e] at hx
  exact ⟨x,connectedComponentIn_subset _ _ hx,a⟩

theorem describes.axis (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U))
    (p : 0 < b) (d : Fin 3) (q) :
    Correct (fun k => (slice U b d k).Nonempty) q (V.axis b d q) := by
  simp_rw [h.intervals op bd p d]
  exact jump_spec _ q

theorem smaller (bd : IsCompact (closure U)) (b d k) :
    IsCompact (closure (slice U b d k)) :=
  bd.of_isClosed_subset isClosed_closure (closure_mono fun _ hx => hx.1)

theorem describes.two (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U))
    (p : 0 < b) (q) :
    Correct (Clip.Cursor.pair fun y z => (slice (slice U b 1 y) b 2 z).Nonempty) q (V.two b q) := by
  apply advance_spec _ (h.axis op bd p 1)
  · exact fun y => (h.slab p 1 y).axis (slice_open op _ _ _) (smaller bd _ _ _) p 2
  intro y
  exact slice_child p (slice_open op _ _ _) _

theorem describes.search (h : V.describes U) (op : IsOpen U) (bd : IsCompact (closure U))
    (p : 0 < b) (q) :
    Correct (fun w => (leaf U b (unpack w)).Nonempty) q (V.nextBlock b q) := by
  change Correct (Clip.Cursor.pair fun x => Clip.Cursor.pair fun y z =>
    (slice (slice (slice U b 0 x) b 1 y) b 2 z).Nonempty) _ _
  apply advance_spec _ (h.axis op bd p 0)
  · exact fun x => (h.slab p 0 x).two (slice_open op _ _ _) (smaller bd _ _ _) p
  intro x
  have e := slice_child p (slice_open op b 0 x) 1
  have g (y) := slice_child p (slice_open (slice_open op b 0 x) b 1 y) 2
  rw [e]
  constructor
  · rintro ⟨y,m⟩
    obtain ⟨z,r⟩ := (g y).mp m
    exact ⟨toLex (y,z),r⟩
  rintro ⟨w,m⟩
  exact ⟨_,(g (ofLex w).1).mpr ⟨(ofLex w).2,m⟩⟩

theorem describes.stream (h : V.describes (interior P)) [Fintype V.Vertex]
    (co : IsCompact P) (reg : closure (interior P) = P) (p : 0 < b) (q) :
    Correct (fun w => w ∈ sortedBlocks (activeBlocks b V.address)) q (V.nextBlock b q) := by
  have e : (fun w => w ∈ sortedBlocks (activeBlocks b V.address)) =
      (fun w => (leaf (interior P) b (unpack w)).Nonempty) := by
    funext w
    rw [← h.atoms.stream_exact p]
    apply propext
    constructor
    · intro m
      obtain ⟨u,r,rfl⟩ := Finset.mem_image.mp m
      rwa [unpack_pack]
    exact fun r => Finset.mem_image.mpr ⟨_,r,pack_unpack _⟩
  rw [e]
  exact h.search isOpen_interior (by rwa [reg]) p q

end View
end SmallCover.Draft.Panels
