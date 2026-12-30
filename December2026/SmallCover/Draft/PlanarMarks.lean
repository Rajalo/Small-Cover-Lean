import SmallCover.Draft.EdgePrograms
import SmallCover.Draft.OpenBoxMark
import SmallCover.Draft.RayShift
import SmallCover.RationalBits

/-! The polygon mark predicate reads just a rational list of edges. The only external geometric implication is crossing parity away from vertices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Ray
set_option maxHeartbeats 2200000

open Set Planar
variable {n B : ℕ} {E : Fin n → Edge} {P : Set Plane}
def EdgeHeight (E : Fin n → Edge) (B : ℕ) := ∀ k v j, RatBits (E k v j) B
structure Boundary (E : Fin n → Edge) (P : Set Plane) : Prop where
  regular : closure (interior P) = P
  edges : ∀ x, x ∈ frontier P ↔ ∃ k, x ∈ segment (E k)
def PolygonParity (E : Fin n → Edge) (P : Set Plane) :=
  ∀ x, x ∉ frontier P → (∀ k v, x.1 ≠ (E k v 0:ℝ)) →
    ((Finset.univ.filter (fun k => up (E k) x)).card % 2 = 1 ↔ x ∈ interior P)

def start (B i j : ℕ) : Plane := (i+1/(scale B:ℝ),j+1/(2:ℝ))
def mark2 (E : Fin n → Edge) (B i j : ℕ) : Bool :=
  (List.finRange n).any (fun k => edgeBox (E k) i j) ||
    decide ((Finset.univ.filter (fun k =>
      edgeRay (E k) (i+1/(scale B:ℚ)) (j+1/2) = true)).card % 2 = 1)

theorem no_vertex {r : ℚ} (h : RatBits r B) (i : ℕ) :
    (i:ℝ)+1/(scale B:ℝ) ≠ (r:ℝ) := by
  obtain ⟨a,d,e,l,_,u⟩ := h
  have lt : d < scale B := lt_of_le_of_lt u (by
    unfold scale; exact pow_lt_pow_right₀ (by norm_num) (by omega))
  have dr : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have sr : (d:ℝ) < scale B := by exact_mod_cast lt
  have pr := dr.trans sr
  rw [e,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast]
  intro g
  have eq : (↑(a - i*d : ℤ):ℝ) = (d:ℝ)/scale B := by
    push_cast
    rw [← (eq_div_iff dr.ne').mp g]
    ring
  have lo : 0 < a-(i:ℤ)*d := by
    exact_mod_cast (show (0:ℝ) < ↑(a-i*d:ℤ) by rw [eq]; exact div_pos dr pr)
  have hi : a-(i:ℤ)*d < 1 := by
    exact_mod_cast (show (↑(a-i*d:ℤ):ℝ) < 1 by rw [eq]; exact (div_lt_one pr).mpr sr)
  omega

theorem cell_traits (B i j : ℕ) :
    IsOpen {x | cell i j x} ∧ IsPreconnected {x | cell i j x} ∧ cell i j (start B i j) := by
  have eq : {x | cell i j x} =
      Ioo (i:ℝ) (i+1) ×ˢ Ioo (j:ℝ) (j+1) := by ext; simp [cell,and_assoc]
  have h : (1:ℝ) < scale B := by exact_mod_cast scale_gt B
  have m : (0:ℝ) < scale B := by linarith
  have s := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<1) h
  rw [eq]
  exact ⟨isOpen_Ioo.prod isOpen_Ioo,isPreconnected_Ioo.prod isPreconnected_Ioo,
    lt_add_of_pos_right _ (one_div_pos.mpr m),by simp only [start]; linarith,
    by simp only [start]; linarith,by simp only [start]; linarith⟩

theorem mark2_iff (D : Boundary E P) (h : EdgeHeight E B) (cross : PolygonParity E P)
    (i j : ℕ) : mark2 E B i j = true ↔ marked (interior P) i j := by
  have edge : (List.finRange n).any (fun k => edgeBox (E k) i j) = true ↔
      (frontier P ∩ {x | cell i j x}).Nonempty := by
    simp only [List.any_eq_true,List.mem_finRange,true_and,edgeBox_iff]
    constructor
    · rintro ⟨k,w,e,c⟩
      exact ⟨w,(D.edges _).mpr ⟨k,e⟩,c⟩
    rintro ⟨w,e,c⟩
    obtain ⟨k,m⟩ := (D.edges _).mp e
    exact ⟨k,w,m,c⟩
  rw [mark2,Bool.or_eq_true,edge,decide_eq_true_eq]
  obtain ⟨op,conn,b⟩ := cell_traits B i j
  apply Iff.symm
  apply box_classification D.regular op conn (show start B i j ∈ {x | cell i j x} from b)
  intro off
  have e : Finset.univ.filter (fun k =>
      edgeRay (E k) (i+1/(scale B:ℚ)) (j+1/2) = true) =
      Finset.univ.filter (fun k => up (E k) (start B i j)) := by
    ext k; simp [edgeRay_iff,start]
  rw [e]
  exact cross _ off (fun k v => no_vertex (h k v 0) i)

end SmallCover.Draft.Ray
