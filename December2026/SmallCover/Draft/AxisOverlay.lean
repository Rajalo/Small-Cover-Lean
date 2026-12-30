import SmallCover.Draft.DistrictDatabase

/-! Reduce the geometric input to a standard planar subdivision by the polygon edges and a list of vertical and horizontal lines. Only comparisons to listed coordinates are used. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
set_option maxHeartbeats 2200000

open Set Exchange
namespace DistrictData
variable {t N q : ℕ} {P : Set XY}

structure Overlay (t : ℕ) where
  face : Fin t → Fin t → Bool
  inside : Fin t → Bool
  above : Fin t → Fin 2 → ℤ → Bool
  below : Fin t → Fin 2 → ℤ → Bool

def cuts (N q : ℕ) := Finset.Icc (-(q:ℤ)) (N+(q:ℤ))
theorem cuts_size (N q : ℕ) : (cuts N q).card = N+2*q+1 := by
  rw [cuts,Int.card_Icc]
  omega

structure Diagram (O : Overlay t) (P : Set XY) (lines : Finset ℤ) where
  D : CellSystem XY (Fin t)
  sample : Fin t → XY
  sample_mem : ∀ i, sample i ∈ D.region i
  poly : ∀ i, Convex ℝ (D.region i)
  face : ∀ i j, O.face i j = true ↔ D.region i ⊆ closure (D.region j)
  mat : ∀ i x, x ∈ D.region i → (O.inside i = true ↔ x ∈ interior P)
  lower : ∀ z ∈ lines, ∀ i x, x ∈ D.region i → ∀ r, (O.above i r z = true ↔ (z:ℝ) < x r)
  upper : ∀ z ∈ lines, ∀ i x, x ∈ D.region i → ∀ r, (O.below i r z = true ↔ x r < (z:ℝ))
  H : ℤ
  bounded : ∀ x ∈ interior P, ∀ i, -(H:ℝ) ≤ x i ∧ x i ≤ H

def order (N q : ℕ) : Fin ((N+q)^2) ≃ (Fin 2 → Fin (N+q)) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun])).symm
def anchor (N q : ℕ) (r : Fin ((N+q)^2)) : Index 2 :=
  fun i => ((order N q r i).val:ℤ) - q

theorem anchor_bounds (r : Fin ((N+q)^2)) (i : Fin 2) :
    anchor N q r i ∈ cuts N q ∧ anchor N q r i + q + 1 ∈ cuts N q := by
  have h := (order N q r i).isLt
  simp only [cuts,Finset.mem_Icc,anchor]
  omega

theorem anchor_all (w : Index 2) (h : (district N ∩ win q w).Nonempty) :
    ∃ r, anchor N q r = w := by
  obtain ⟨x,a,b⟩ := h
  have bounds (i) : 0 ≤ w i + (q:ℤ) ∧ w i < N := by
    have l : (0:ℝ) < w i+(q:ℝ)+1 := (a i).1.trans (b i).2
    have u := (b i).1.trans (a i).2
    have l' : 0 < w i+(q:ℤ)+1 := by exact_mod_cast l
    exact ⟨by omega,by exact_mod_cast u⟩
  let v (i) : Fin (N+q) := ⟨(w i+q).toNat,by have := bounds i; omega⟩
  obtain ⟨r,e⟩ := (order N q).surjective v
  refine ⟨r,funext fun i => ?_⟩
  simp only [anchor,e,v]
  have := bounds i
  omega

def read (O : Overlay t) (N q : ℕ) : DistrictData t ((N+q)^2) where
  face := O.face
  material := O.inside
  tile i := decide (∀ r, O.above i r 0 = true ∧ O.below i r N = true)
  clean i := decide (∀ r, ∀ k ∈ cuts N q, O.above i r k = true ∨ O.below i r k = true)
  window z i := decide (∀ r, O.above i r (anchor N q z r) = true ∧
    O.below i r (anchor N q z r + q + 1) = true)

variable {O : Overlay t} (D : Diagram O P (cuts N q))
theorem read_tile (i x) (g : x ∈ D.D.region i) :
    (read O N q).tile i = true ↔ x ∈ district N := by
  have a : (0:ℤ) ∈ cuts N q := by rw [cuts,Finset.mem_Icc]; omega
  have b : (N:ℤ) ∈ cuts N q := by rw [cuts,Finset.mem_Icc]; omega
  simp only [read,decide_eq_true_eq,district,Set.mem_setOf_eq,D.lower _ a _ _ g,
    D.upper _ b _ _ g,Int.cast_zero,Int.cast_natCast]

theorem read_clean (i x) (g : x ∈ D.D.region i) (m : x ∈ district N) :
    (read O N q).clean i = true ↔ x ∈ off 2 := by
  simp only [read,decide_eq_true_eq]
  constructor
  · intro e r
    have l : (0:ℤ) ≤ ⌊x r⌋ := Int.floor_nonneg.mpr (m r).1.le
    have u : ⌊x r⌋ < (N:ℤ) := Int.floor_lt.mpr (by simpa using (m r).2)
    have h : ⌊x r⌋ ∈ cuts N q := by rw [cuts,Finset.mem_Icc]; omega
    rcases e r _ h with a|b
    · exact (D.lower _ h _ _ g r).mp a
    exact (not_lt_of_ge (Int.floor_le (x r)) ((D.upper _ h _ _ g r).mp b)).elim
  intro e r k hk
  rw [D.lower k hk _ _ g r,D.upper k hk _ _ g r]
  rcases lt_trichotomy (k:ℝ) (x r) with a|a|a
  · exact .inl a
  · have b := e r
    rw [← a,Int.floor_intCast] at b
    exact (lt_irrefl _ b).elim
  exact .inr a

def fromDiagram (D : Diagram O P (cuts N q)) : (read O N q).Geometry P N q where
  D := D.D
  z := anchor N q
  found := anchor_all
  face := D.face
  poly := D.poly
  mat := D.mat
  inside := read_tile D
  good := read_clean D
  square := by
    intro z i x g
    simp only [read,decide_eq_true_eq,win,Set.mem_setOf_eq]
    apply forall_congr'
    intro r
    rw [D.lower _ (anchor_bounds z r).1 i x g r,D.upper _ (anchor_bounds z r).2 i x g r]
    push_cast; rfl
  H := D.H
  bounded := D.bounded
end DistrictData

end SmallCover.Draft.Grid
