import SmallCover.Draft.Routes

/-! The exact integer addresses for arbitrary k, including coincident
blocks only once. The budget is independent of the graph order. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
set_option maxHeartbeats 1200000
variable {k : ℕ}

def o (i : Fin k) : ℤ := 40*(i.val+1 : ℤ)
def span (k : ℕ) : ℤ := 40*(k : ℤ)

theorem limits (i : Fin k) : 40 ≤ o i ∧ o i ≤ span k := by
  unfold o span
  omega

def rail (l r b t u v : ℤ) :=
  (l < u ∧ u < r ∧ (v = b ∨ v = t)) ∨ (b < v ∧ v < t ∧ (u = l ∨ u = r))

def row (i : Fin k) := rail (-o i) (span k+o i) (-o i) (o i)
def col (i : Fin k) := rail (-o i-20) (o i) (-o i-20) (span k+o i+20)

def occupied (k : ℕ) (u v : ℤ) :=
  (∃ i : Fin k, row i u v) ∨ (∃ j : Fin k, col j u v) ∨
  ∃ i j : Fin k, (u-o j,v-o i) ∈ pattern

def axis (k : ℕ) := Finset.Icc (-span k-20) (2*span k+20)
def blocks (k : ℕ) := (axis k ×ˢ axis k).filter fun z => occupied k z.1 z.2

theorem patch_bounds : ∀ z ∈ pattern, 0 ≤ z.1 ∧ z.1 ≤ 9 ∧ 0 ≤ z.2 ∧ z.2 ≤ 9 := by decide
theorem exclusions : ∀ z ∈ forbidden, -1 ≤ z.1 ∧ z.1 ≤ 9 ∧ -1 ≤ z.2 ∧ z.2 ≤ 9 ∧
    z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z ∉ pattern := by decide

theorem member (u v : ℤ) : (u,v) ∈ blocks k ↔ occupied k u v := by
  simp only [blocks, Finset.mem_filter, Finset.mem_product, axis, Finset.mem_Icc]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  rcases h with ⟨i,h⟩|⟨i,h⟩|⟨i,j,h⟩
  · have := limits i
    unfold row rail at h
    omega
  · have := limits i
    unfold col rail at h
    omega
  · have := limits i
    have := limits j
    have z := patch_bounds _ h
    dsimp only at z
    omega

theorem budget (k : ℕ) : (blocks k).card ≤ (120*k+41)^2 := by
  apply (Finset.card_filter_le _ _).trans
  rw [Finset.card_product, sq]
  have a : (axis k).card = 120*k+41 := by rw [axis, Int.card_Icc,span]; omega
  rw [a]

theorem budget_pos (hk : 0 < k) : 0 < (blocks k).card := by
  let i : Fin k := ⟨0,hk⟩
  have := limits i
  exact Finset.card_pos.mpr ⟨(0,o i),(member ..).mpr (.inl ⟨i,.inl ⟨by omega,by omega,.inr rfl⟩⟩)⟩

theorem unique_origin (i j : Fin k) {u v : ℤ} (hu : -1 ≤ u ∧ u ≤ 9)
    (hv : -1 ≤ v ∧ v ≤ 9) (h : o i + u = o j + v) : i = j ∧ u = v := by
  unfold o at h
  exact ⟨Fin.ext (by omega),by omega⟩

theorem grid_patch (i j : Fin k) : Patch (blocks k) (o j) (o i) := by
  constructor
  · intro u v hv
    apply (member ..).mpr
    exact .inr (.inr ⟨i,j,by simpa only [add_sub_cancel_left]⟩)
  intro u v hv h
  have e := exclusions _ hv
  dsimp only at e
  rcases (member ..).mp h with ⟨n,r⟩|⟨n,r⟩|⟨l,n,r⟩
  · unfold row rail o span at r
    omega
  · unfold col rail o span at r
    omega
  · have w := patch_bounds _ r
    dsimp only at w
    obtain ⟨rfl,_⟩ := unique_origin i l (u:=v) (v:=o i+v-o l) (by omega) (by omega) (by omega)
    obtain ⟨rfl,_⟩ := unique_origin j n (u:=u) (v:=o j+u-o n) (by omega) (by omega) (by omega)
    rw [add_sub_cancel_left,add_sub_cancel_left] at r
    exact e.2.2.2.2.2.2 r

def closeTo (l r u : ℤ) := (l ≤ u ∧ u ≤ l+1) ∨ (r-1 ≤ u ∧ u ≤ r)

theorem perimeter {l r b t : ℤ} {B : Finset Addr}
    (hw : l+3 ≤ r) (hh : b+3 ≤ t)
    (inside : ∀ u v, rail l r b t u v → (u,v) ∈ B)
    (nearby : ∀ u v, closeTo l r u → closeTo b t v → (u,v) ∈ B → rail l r b t u v) :
    Frame B l r b t := by
  have on (u v) (h : rail l r b t u v) := inside u v h
  have off (u v) (hu : closeTo l r u) (hv : closeTo b t v)
      (no : ¬ rail l r b t u v) : (u,v) ∉ B := fun h => no (nearby u v hu hv h)
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i a c => on _ _ (.inl ⟨by omega,by omega,.inr rfl⟩)
  · exact fun i a c => on _ _ (.inl ⟨by omega,by omega,.inl rfl⟩)
  · exact fun i a c => on _ _ (.inr ⟨by omega,by omega,.inl rfl⟩)
  · exact fun i a c => on _ _ (.inr ⟨by omega,by omega,.inr rfl⟩)
  all_goals
    refine ⟨on _ _ ?_,on _ _ ?_,off _ _ ?_ ?_ ?_,off _ _ ?_ ?_ ?_⟩ <;>
      simp [closeTo,rail] <;> omega

theorem grid_row (i : Fin k) :
    Frame (blocks k) (-o i) (span k+o i) (-o i) (o i) := by
  have := limits i
  apply perimeter (by omega) (by omega) (fun u v h => (member ..).mpr (.inl ⟨i,h⟩))
  intro u v hu hv h
  simp only [closeTo,o,span] at hu hv
  rcases (member ..).mp h with ⟨j,g⟩|⟨j,g⟩|⟨j,n,g⟩
  · by_cases e : i = j
    · subst j; exact g
    have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
    unfold row rail o span at g
    omega
  · unfold col rail o span at g
    omega
  · have w := patch_bounds _ g
    dsimp only [o] at w
    omega

theorem grid_col (i : Fin k) :
    Frame (blocks k) (-o i-20) (o i) (-o i-20) (span k+o i+20) := by
  have := limits i
  apply perimeter (by omega) (by omega) (fun u v h => (member ..).mpr (.inr (.inl ⟨i,h⟩)))
  intro u v hu hv h
  simp only [closeTo,o,span] at hu hv
  rcases (member ..).mp h with ⟨j,g⟩|⟨j,g⟩|⟨j,n,g⟩
  · unfold row rail o span at g
    omega
  · by_cases e : i = j
    · subst j; exact g
    have ne : i.val ≠ j.val := fun eq => e (Fin.ext eq)
    unfold col rail o span at g
    omega
  · have w := patch_bounds _ g
    dsimp only [o] at w
    omega
end SmallCover.Draft.Mesh
