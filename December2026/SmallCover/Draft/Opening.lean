import SmallCover.Draft.SlitRoof

/-! Lemma 28 with input given by finite rational rectangles, boundary
cycles and marked top edges. The rest of each simple cycle after its
marked open unit segment is the connected complementary arc. No heights
of first hits, ordering of the links or properties of the cut are inputs. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Surgery
open Set Filter Topology
set_option maxHeartbeats 2800000

open Bars

variable {n : ℕ} {L : List Rect} {a b : Fin n → ℤ}

structure Marked (L : List Rect) (a b : Fin n → ℤ) where
  pos : positive (entries L)
  orth : orthogonal (material (entries L))
  C : Option (Fin n) → Set Plane
  surface : frontier (material (entries L)) = ⋃ j, C j
  outside : IsConnected (C none)
  separate : ∀ j k, j ≠ k → Disjoint (C j) (C k)
  H : Fin n → Set Plane
  holes : ∀ i, Disjoint (H i) (material (entries L))
  bounded : ∀ i, IsCompact (closure (H i))
  edges : ∀ i, frontier (H i) = C (some i)
  highest : ∀ i, ∀ p ∈ C (some i), p.2 ≤ (b i:ℝ)
  rest : Fin n → Set Plane
  arc : ∀ i, IsConnected (rest i)
  west : ∀ i, ((a i:ℝ),(b i:ℝ)) ∈ rest i
  east : ∀ i, ((a i:ℝ)+1,(b i:ℝ)) ∈ rest i
  clear : ∀ i, ∀ x : ℝ, (a i:ℝ) < x → x < (a i:ℝ)+1 → (x,(b i:ℝ)) ∉ rest i
  whole : ∀ i, C (some i) = rest i ∪ horiz (a i) ((a i:ℝ)+1) (b i)

theorem Marked.prepared (M : Marked L a b) :
    ∃ D : Cycles n, D.P = material (entries L) ∧ D.a = a ∧ (D.b = fun i => (b i:ℝ)) ∧ D.F = entries (strips L) := by
  let F := entries (strips L)
  obtain ⟨g,e⟩ := vertical_input M.pos
  have find (i : Fin n) : ∃ z ∈ F, z.col = a i ∧ z.bot = b i := by
    have dis := M.holes i
    rw [← e] at dis
    apply roof_bar g dis (M.bounded i)
    · rw [M.edges]; exact M.highest i
    · rw [e,M.surface,M.edges]; exact subset_iUnion M.C (some i)
    · rw [M.edges,M.whole]
      exact .inr ⟨⟨by dsimp; linarith,by dsimp; linarith⟩,rfl⟩
  choose z hz w using find
  let D : Cycles n := {
    F := F
    subd := g
    orth := e.symm ▸ M.orth
    C := M.C
    surface := e.symm ▸ M.surface
    outer := M.outside
    separate := M.separate
    bar := z
    present := hz
    maximum := fun i => by rw [(w i).2]; exact M.highest i
    rest := M.rest
    arc := M.arc
    west := fun i => by rw [(w i).1,(w i).2]; exact M.west i
    east := fun i => by rw [(w i).1,(w i).2]; exact M.east i
    clear := fun i => by rw [(w i).1,(w i).2]; exact M.clear i
    whole := fun i => by rw [(w i).1,(w i).2]; exact M.whole i }
  exact ⟨D,e,funext (fun i => (w i).1),funext (fun i => congrArg Int.cast (w i).2),rfl⟩

theorem marked_channels (M : Marked L a b) {w : ℤ} (hw : 0 < w) :
    ∃ t : Fin n → ℤ,
    let P := material (entries L)
    let Q := cut P (slits a (fun i => b i) (fun i => t i))
    let A := unitImage w P
    let B := unitImage w Q
    (∀ i, ∀ x ∈ Icc ((a i:ℝ)+lo i) ((a i:ℝ)+hi i),
      IsLeast {y | (b i:ℝ) < y ∧ (x,y) ∈ frontier P} (t i:ℝ)) ∧
    simple B ∧ B ⊆ A ∧ AtScale (Cycles.factor n*w) B ∧
    (turns B \ turns A).Finite ∧ (turns B \ turns A).ncard ≤ 4*n ∧
    (∀ (j : ℤ) (s y : ℝ), 1/(w:ℝ)/2 < s → s < 1/(w:ℝ) →
      (((j:ℝ)/w+s,y) ∈ B ↔ ((j:ℝ)/w+s,y) ∈ A)) ∧
    ∀ K, (HasBoxes 1 B K ↔ HasBoxes 1 A K) ∧ (discoCover 1 B K ↔ discoCover 1 A K) ∧
      (discoPartition 1 B K ↔ discoPartition 1 A K) := by
  obtain ⟨D,hp,ha,hb,_⟩ := M.prepared
  refine ⟨fun i => (D.bar i).top,?_⟩
  have openD := D.opening hw
  have eq : cut (material (entries L)) (slits a (fun i => b i) (fun i => (D.bar i).top)) = D.Q := by
    rw [Cycles.Q,hp,ha,hb]; rfl
  dsimp only
  rw [eq,← hp]
  refine ⟨?_,openD.1,openD.2.1,openD.2.2.1,openD.2.2.2.1,openD.2.2.2.2.1,
    openD.2.2.2.2.2,D.exact_budget hw⟩
  intro i x hx
  have sub : x ∈ Icc (D.l i) (D.r i) := by rw [Cycles.l,Cycles.r,ha]; exact hx
  have hit := D.first i sub
  rw [hb] at hit
  exact hit

end SmallCover.Draft.Mesh.Surgery

