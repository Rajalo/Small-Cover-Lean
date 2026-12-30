import SmallCover.WordRamGrid
import Mathlib.Topology.Order.IntermediateValue

/-! Lemma 2. A translated scan box with size polynomial in the cover number, independent of the magnitude of the input coordinates. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scan
set_option maxHeartbeats 2200000

open Set
variable {P : Set Point3} {F : Type*} {a b : ℝ}
def slab (a b : ℝ) := Finset.Icc (⌊a⌋-1) ⌊b⌋
structure Extrema (P : Set Point3) (f : Point3 → ℝ) (a b : ℝ) : Prop where
  lo : a ∈ f '' P
  hi : b ∈ f '' P
  bounds : ∀ x ∈ P, f x ∈ Icc a b

theorem span (f : Point3 → ℝ) (cont : Continuous f) (conn : IsPreconnected P)
    (h : Extrema P f a b) (O : Finset F) (r : F → ℝ)
    (cov : ∀ x ∈ P, ∃ i ∈ O, f x ∈ Icc (r i) (r i+1)) :
    (slab a b).card ≤ 2*O.card+2 := by
  obtain ⟨x,hx,rfl⟩ := h.lo
  obtain ⟨y,hy,rfl⟩ := h.hi
  let W (i : F) : Finset ℤ := {⌊r i⌋,⌊r i⌋+1}
  have sub : slab (f x) (f y) ⊆ {⌊f x⌋-1,⌊f x⌋} ∪ O.biUnion W := by
    intro k hk
    obtain ⟨l,u⟩ := Finset.mem_Icc.mp hk
    rw [Finset.mem_union]
    by_cases le : k ≤ ⌊f x⌋
    · left
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    right
    have hg : (k:ℝ) ∈ Icc (f x) (f y) := ⟨(Int.floor_lt.mp (lt_of_not_ge le)).le,Int.le_floor.mp u⟩
    obtain ⟨p,hp,ep⟩ := conn.intermediate_value hx hy cont.continuousOn hg
    obtain ⟨i,hi,ll,uu⟩ := cov p hp
    rw [ep] at ll uu
    have h₁ : ⌊r i⌋ ≤ k := Int.floor_le_iff.mpr (by linarith)
    have h₂ : k ≤ ⌊r i⌋+1 := by
      have h' : (k:ℝ) < (⌊r i⌋:ℝ) + 1 + 1 := by linarith [Int.lt_floor_add_one (r i)]
      have h'' : k < ⌊r i⌋+1+1 := by exact_mod_cast h'
      omega
    exact Finset.mem_biUnion.mpr ⟨i,hi,by simp only [W,Finset.mem_insert,Finset.mem_singleton]; omega⟩
  have pair (i j : ℤ) : ({i,j} : Finset ℤ).card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  have hW : (O.biUnion W).card ≤ O.card * 2 := by
    refine Finset.card_biUnion_le.trans ?_
    simpa using Finset.sum_le_sum (s:=O) (f:=fun i => (W i).card) (g:=fun _ => 2)
      (fun i _ => pair _ _)
  have hC := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  exact hC.trans ((Nat.add_le_add (pair _ _) hW).trans (by omega))

structure Box (P : Set Point3) (l u : Point3) : Prop where
  X : Extrema P Prod.fst l.1 u.1
  Y : Extrema P (fun p => p.2.1) l.2.1 u.2.1
  Z : Extrema P (fun p => p.2.2) l.2.2 u.2.2

def scan (l u : Point3) := (slab l.1 u.1).product
    ((slab l.2.1 u.2.1).product (slab l.2.2 u.2.2))

theorem scan_size {l u : Point3} (h : Box P l u) (conn : IsPreconnected P)
    (O : Finset F) (r : F → Point3) (cov : Covers (fun i x => x ∈ unitCube (r i)) P O) :
    (scan l u).card ≤ (2*O.card+2)^3 := by
  have x := span _ continuous_fst conn h.X O (fun i => (r i).1) (by
    intro p hp
    obtain ⟨i,hi,c⟩ := cov p hp
    exact ⟨i,hi,c.1,c.2.1⟩)
  have y := span _ (continuous_fst.comp continuous_snd) conn h.Y O (fun i => (r i).2.1) (by
    intro p hp
    obtain ⟨i,hi,c⟩ := cov p hp
    exact ⟨i,hi,c.2.2.1,c.2.2.2.1⟩)
  have z := span _ (continuous_snd.comp continuous_snd) conn h.Z O (fun i => (r i).2.2) (by
    intro p hp
    obtain ⟨i,hi,c⟩ := cov p hp
    exact ⟨i,hi,c.2.2.2.2⟩)
  simp only [scan,Finset.product_eq_sprod,Finset.card_product]
  exact (Nat.mul_le_mul x (Nat.mul_le_mul y z)).trans (by ring_nf; exact le_rfl)

theorem slab_has {v : ℝ} {k : ℤ} (h : v ∈ Icc a b) (l : (k:ℝ) ≤ v) (u : v ≤ k+1) :
    k ∈ slab a b := by
  have hu : k ≤ ⌊b⌋ := Int.le_floor.mpr (l.trans h.2)
  have hl : ⌊a⌋ < k+2 := Int.floor_lt.mpr (by push_cast; linarith [h.1])
  exact Finset.mem_Icc.mpr ⟨by omega,hu⟩

theorem scan_has {l u : Point3} (h : Box P l u) {z : Grid3} (hz : z ∈ occupiedGrid P) :
    z ∈ scan l u := by
  obtain ⟨p,hp,hu⟩ := hz
  have m := interior_subset hp
  obtain ⟨a,b,c,d,e,g⟩ := (show p ∈ unitCube (gridCorner z) from interior_subset hu)
  exact Finset.mem_product.mpr ⟨slab_has (h.X.bounds p m) a b, Finset.mem_product.mpr
    ⟨slab_has (h.Y.bounds p m) c d,slab_has (h.Z.bounds p m) e g⟩⟩

theorem rational_scan {n : ℕ} (A : Matrix (Fin n) (Fin 3) ℚ) (b : Fin n → ℚ)
    (inside : (Fin n → AffineSign) → Bool) (f : Fin n → Point3 →L[ℝ] ℝ)
    (hf : spatialMatrix f = fun j k => (A j k:ℝ)) {l u : Point3}
    (h : Box (RationalInputRegion b inside f) l u) (z : Grid3) :
    z ∈ (scan l u).filter (fun v => rationalOccupiedFlag A b inside (rationalGridCorner v) = true) ↔
      z ∈ occupiedGrid (RationalInputRegion b inside f) := by
  rw [Finset.mem_filter,rationalOccupiedFlag_correct A b inside _ f hf,rationalGridCorner_cast]
  exact ⟨And.right,fun hz => ⟨scan_has h hz,hz⟩⟩

end SmallCover.Draft.Scan
