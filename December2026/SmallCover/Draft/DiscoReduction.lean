import SmallCover.Draft.Disco

/-! Apply the exact disconnected partition argument to the full
reduction. Channels may have arbitrary heights. This result does not
require a topological claim about the number of boundary cycles. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {m k n : ℕ} {G : ℤ → ℤ → Prop}

theorem material_parts {S : Set Rect} (fin : S.Finite) (h : positive S) : Parts (material S) := by
  induction S,fin using Set.Finite.induction_on with
  | empty => simpa [material] using Parts.empty
  | @insert e S _ _ ih =>
    have p := h e (mem_insert _ _)
    have r : Parts (box e) := .basic (Int.cast_lt.mpr p.1) (Int.cast_lt.mpr p.2)
    have g := ih (fun f hf => h f (mem_insert_of_mem _ hf))
    rw [show insert e S = {e} ∪ S by ext w; simp,material_union,one_face]
    exact .union r g

theorem Parts.stretching {P : Set Plane} (h : Parts P) {c : ℝ} (hc : 0 < c) :
    Parts (stretch c P) := by
  induction h with
  | empty => simpa [stretch] using Parts.empty
  | @basic l r b t x y =>
    have eq : stretch c (Icc l r ×ˢ Icc b t) = Icc (c*l) (c*r) ×ˢ Icc (c*b) (c*t) := by
      ext p
      constructor
      · rintro ⟨w,⟨⟨a,g⟩,d,e⟩,rfl⟩
        exact ⟨⟨mul_le_mul_of_nonneg_left a hc.le,mul_le_mul_of_nonneg_left g hc.le⟩,
          mul_le_mul_of_nonneg_left d hc.le,mul_le_mul_of_nonneg_left e hc.le⟩
      · rintro ⟨⟨a,g⟩,d,e⟩
        refine ⟨(p.1/c,p.2/c),⟨⟨?_,?_⟩,?_,?_⟩,Prod.ext (mul_div_cancel₀ _ hc.ne')
          (mul_div_cancel₀ _ hc.ne')⟩
        · exact (le_div_iff₀ hc).mpr ((mul_comm l c).trans_le a)
        · exact (div_le_iff₀ hc).mpr (g.trans_eq (mul_comm c r))
        · exact (le_div_iff₀ hc).mpr ((mul_comm b c).trans_le d)
        · exact (div_le_iff₀ hc).mpr (e.trans_eq (mul_comm c t))
    rw [eq]
    exact .basic (mul_lt_mul_of_pos_left x hc) (mul_lt_mul_of_pos_left y hc)
  | union _ _ a b => rw [stretch,image_union]; exact .union a b

theorem polygon.parts {P : Set Plane} (h : polygon P) : Parts P := by
  obtain ⟨D,S,hd,fin,pos,rfl⟩ := h.2.2.1
  exact (material_parts fin pos).stretching (by positivity : 0 < (D:ℝ)⁻¹)

def cutOutput (G : ℤ → ℤ → Prop) (m k : ℕ) (a : Fin n → ℤ) (b t : Fin n → ℝ) :=
  unitImage (width m k) (cut (domain G m k) (slits a b t))

theorem cut_parts (G : ℤ → ℤ → Prop) (hm : 4 ≤ m) (hk : 0 < k)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) : Parts (cutOutput G m k a b t) := by
  obtain ⟨fin,ord,_⟩ := (network_net G hm hk).body
  have p : Parts (domain G m k) := by
    rw [domain,scaled_rectangles (budget_pos hk) ord]
    exact material_parts (fin.image _) (positive_thick _ ord)
  have g : Parts (cut (domain G m k) (slits a b t)) :=
    p.cut_rectangles (channel a b t) (fun i => ⟨_,_,_,_,rfl⟩)
  have := width_pos hm k
  exact g.stretching (by positivity : 0 < (width m k:ℝ)⁻¹)

theorem cut_equivalence (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    let Q := cutOutput G m k a b t
    ((∃ L ≤ (blocks k).card, discoCover 1 Q L) ↔ Clique G m k) ∧
    ((∃ L ≤ (blocks k).card, discoPartition 1 Q L) ↔ Clique G m k) := by
  let Q := cutOutput G m k a b t
  have e := disco_equivalence (by norm_num : (0:ℝ) < 1) (cut_parts G hm hk a b t)
  have c : (∃ L ≤ (blocks k).card, HasBoxes 1 Q L) ↔ Clique G m k :=
    unit_slits hm hk ir a b t
  exact ⟨(exists_congr fun i => and_congr_right (fun _ => (e i).2)).trans c,
    (exists_congr fun i => and_congr_right (fun _ => (e i).1)).trans c⟩

theorem uncut_partition (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a) :
    (∃ L ≤ (blocks k).card, discoPartition 1 (output G m k) L) ↔ Clique G m k :=
  (exists_congr fun i => and_congr_right fun _ =>
    (disco_equivalence (by norm_num : (0:ℝ) < 1) (output_polygon G hm hk).parts i).1).trans
      (boxes_iff_clique hm hk ir)

end SmallCover.Draft.Mesh
