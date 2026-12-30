import SmallCover.Draft.CommonRefinement

/-! Length, coordinate size and bit charge for arbitrary explicitly represented hulls. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Events Grid Set Ray
variable {I : Type}
theorem get_sizes {L : List Triple} {p : ℕ}
    (g : ∀ x ∈ L, ∀ i j, |(x i j).num| ≤ (2:ℤ)^p ∧ ((x i j).den:ℤ) ≤ (2:ℤ)^p) :
    inputHeight L.get p := fun i => g (L.get i) (List.get_mem L i)

theorem assemble_budget (S : Subdivision) (ids : List I) (F : Hulls I) (w : ℕ)
    (all : ∀ i, i ∈ ids) (h : F.sized w)
    (reg : closure (interior (⋃ i, F.piece i)) = ⋃ i, F.piece i) :
    let p := overlayBudget S.C S.degree ids.length w
    let L := assemble S ids F
    L.work ≤ assemblyTime ids.length p ∧ L.val.length ≤ p ∧ inputHeight L.val.get p := by
  intro p L
  have w₁ := assembly_time S ids F all h
  have w₂ := (assembly_exact S ids F all h.1 reg).2
  have w₃ := (S.bound ids F w all h).2.1
  exact ⟨w₁.1,Nat.le_trans w₂ w₃,get_sizes (L:=L.val) w₁.2⟩

end SmallCover.Draft.Stars
