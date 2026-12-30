import SmallCover.Draft.PanelWorkspace

noncomputable section
open scoped Classical
namespace SmallCover.Draft.Panels
set_option maxHeartbeats 2200000
set_option maxRecDepth 2600

open Set Grid Stars Stars.Fans

namespace View
variable {J : Type} [Fintype J] {U P : Set Space} (V : View J) (C : Connectivity)

/-- Implicit atom and open-face representation. An atom is a single
index. An incidence can be tested on each sign of the shared face
or existentially, to test geometric adjacency. -/
def Representation (U : Set Space) : Prop :=
  Atoms U V.address V.patch ∧
    (∀ a, Function.Bijective ((V.voxel a).decode C)) ∧
    ∀ a c (r : V.Label C a) (s : V.Label C c),
      (∀ x, V.incident C r s (key (V.pair a c).tab.D x) ↔
        across a c x ∧ x ∈ U ∧ x ∈ closure (V.patch (V.atom C r)) ∧
          x ∈ closure (V.patch (V.atom C s))) ∧
      (V.adjacent C r s ↔ faceEdge U V.address V.patch (V.atom C r) (V.atom C s))

theorem represents_all (h : V.describes U) (op : IsOpen U) :
    V.Representation C U :=
  ⟨h.atoms,fun a => (h.cut 0 a).decode_all C,
    fun _ _ r s => ⟨h.patches C r s,h.edge_test C op r s⟩⟩

open Scheme Events Ray Scratch Clip Clip.Cursor Clip.Position
/-- Lemma 17, with the time in the number of mesh triangles relaxed.
Both the spatial coefficient and the work exponent are fixed before
choosing the number of triangles, voxel, or inverse grid spacing. -/
theorem linear_voxel :
    ∃ d D : ℕ, ∀ {n : ℕ} [NeZero n] {M : Fin n → Grid.Triple} {P : Set Space},
      Triangulated M (charts '' P) → IsCompact P → FaceIncidence M →
      ∀ {b : ℕ} (p : 0 < b),
        let W := compactView M b
        let Y := zoom (0:Space) p '' P
        W.Representation C (interior Y) ∧
        peak C n ≤ D*n ∧ work C n ≤ (n+2)^d ∧
        ∀ a c, (W.pair a c).tab.seq.length ≤ slots (rows n) ∧
          ∀ i j : (W.voxel a).Slot,
            C.queries (W.voxel a).matrix i j ≤ (slots (rows n)+2)^C.degree ∧
            C.scratch (W.voxel a).matrix i j ≤ C.regs := by
  obtain ⟨d,f⟩ := degree C
  refine ⟨d,75474+C.regs,?_⟩
  intro n inst M P T co inc b p W Y
  have w : W.describes (interior Y) := by
    dsimp only [W,Y]
    rw [compact_eq]
    exact (scale T co inc p).opened
  refine ⟨W.represents_all C w isOpen_interior,space C n,f n,?_⟩
  intro a c
  obtain ⟨g,u,_⟩ := pair_size n
  refine ⟨(W.pair a c).tab.length.trans ?_,fun i j => ?_⟩
  · unfold slots
    exact Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_left 2 g) 1) _)
  have z := calls C u (W.voxel a) i j
  exact ⟨z.2.1,z.2.2.1⟩

end View
end SmallCover.Draft.Panels
