import SmallCover.Draft.Normalization

/-! Section 5 in the original unit convention. Output is a rational
orthogonal domain with local boundary charts. Even the relaxation to
arbitrary closed squares gives no false positives. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {m k : ℕ} {G : ℤ → ℤ → Prop}

def output (G : ℤ → ℤ → Prop) (m k : ℕ) :=
  unitImage (width m k) (domain G m k)

theorem width_pos (hm : 4 ≤ m) (k : ℕ) : 0 < width m k := by
  have pos := (scale_bounds (m:=m) (by omega)).2.2
  unfold width side
  positivity

theorem output_polygon (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (hk : 0 < k) :
    polygon (output G m k) :=
  normalized_mesh (width_pos hm k) (budget_pos hk) (network_net G hm hk).body

theorem forward_cover (hm : 4 ≤ m) (hk : 0 < k) (c : Clique G m k) :
    unitCover (output G m k) (blocks k).card :=
  normalize_plan (D:=len m) (budget_pos hk) (width_pos hm k) (network_plan hm hk c)

theorem reverse_squares (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    {L : ℕ} (hL : L ≤ (blocks k).card) (h : HasBoxes 1 (output G m k) L) :
    Clique G m k :=
  (network_equivalence hm hk ir).2.2.mp
    ((normalized_boxes (width_pos hm k)).mp (add_boxes hL h))

/-- Lemma 26. No hypothesis on the material, offset realization,
connectivity, or regularity of the constructed instance. -/
theorem thickened_reduction (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    polygon (output G m k) ∧ (blocks k).card ≤ (120*k+41)^2 ∧
    (Clique G m k → unitCover (output G m k) (blocks k).card) ∧
    (∀ L ≤ (blocks k).card, HasBoxes 1 (output G m k) L → Clique G m k) :=
  ⟨output_polygon G hm hk,budget k,forward_cover hm hk,fun _ => reverse_squares hm hk ir⟩

theorem cover_iff_clique (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    (∃ L ≤ (blocks k).card, unitCover (output G m k) L) ↔ Clique G m k :=
  ⟨by rintro ⟨_,g,h⟩; exact reverse_squares hm hk ir g h.boxes,
   fun c => ⟨_,le_rfl,forward_cover hm hk c⟩⟩

theorem boxes_iff_clique (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    (∃ L ≤ (blocks k).card, HasBoxes 1 (output G m k) L) ↔ Clique G m k :=
  ⟨by rintro ⟨_,g,h⟩; exact reverse_squares hm hk ir g h,
   fun c => ⟨_,le_rfl,(forward_cover hm hk c).boxes⟩⟩

/-- A two-sided decision reduction even if a different model of jobs
is used between the restricted forward and unrestricted reverse classes. -/
theorem intermediate_problem (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (feasible : Set Plane → ℕ → Prop)
    (sufficient : ∀ P L, unitCover P L → feasible P L)
    (necessary : ∀ P L, feasible P L → HasBoxes 1 P L) :
    (∃ L ≤ (blocks k).card, feasible (output G m k) L) ↔ Clique G m k :=
  ⟨by rintro ⟨_,g,h⟩; exact reverse_squares hm hk ir g (necessary _ _ h),
   fun c => ⟨_,le_rfl,sufficient _ _ (forward_cover hm hk c)⟩⟩

theorem unit_slits {n : ℕ} (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    let R := unitImage (width m k) (cut (domain G m k) (slits a b t))
    (∃ L ≤ (blocks k).card, HasBoxes 1 R L) ↔ Clique G m k := by
  have h := (normalized_boxes (width_pos hm k)).trans (network_slits hm hk ir a b t)
  exact ⟨by rintro ⟨L,l,c⟩; exact h.mp (add_boxes l c),fun g => ⟨_,le_rfl,h.mpr g⟩⟩

end SmallCover.Draft.Mesh
