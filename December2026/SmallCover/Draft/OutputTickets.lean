import SmallCover.Draft.FaceCharge
import SmallCover.Draft.BuyShift

/-! Explicit expansion. Iterate first over the records and their selected jobs, then over the integer ranks of that face. Empty records therefore perform no lattice bisections. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Scheme
set_option maxHeartbeats 2200000

open Set Ray Reuse Lattice
open Reuse.Template
variable {J W : Type} [Fintype J] (T : Template J) (F : Counter) (H : ℕ) (r : Ev J)
    (R : Key J → Finset W)

def total := ∑ k ∈ T.live F H r, T.multiplicity F H k * (R k).card
abbrev Ticket (T : Template J) (F : Counter) (H : ℕ) (W : Type) :=
  Σ k : Key J, W × Fin (T.multiplicity F H k)

def requests : Finset (Ticket T F H W) :=
  (T.live F H r).sigma (fun k => (R k).product Finset.univ)
def pointAt (j : Ticket T F H W) :=
  sampleLatticeCode F.count H (T.inequalities H j.1) j.2.2.val

theorem requests_card : (requests T F H r R).card = total T F H r R := by
  simp only [requests,Finset.card_sigma,Finset.product_eq_sprod,Finset.card_product,Finset.card_univ,Fintype.card_fin,total]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem ticket_ok (j : Ticket T F H W) :
    pointAt T F H j ∈ origins H ∧ T.index (pointAt T F H j) = j.1 := by
  have z := (sampleLatticeCode_correct F.count F.exactCount H (T.inequalities H j.1)
    j.2.2.val j.2.2.isLt).1
  rw [face_codes,Finset.mem_filter] at z
  exact z

theorem ticket_job (z : RawTranslation) (w : W) :
    (∃ j ∈ requests T F H r R, pointAt T F H j = z ∧ j.2.1 = w) ↔
      z ∈ origins H ∧ w ∈ R (T.index z) := by
  constructor
  · rintro ⟨j,a,rfl,rfl⟩
    obtain ⟨g,e⟩ := ticket_ok T F H j
    rw [e]
    exact ⟨g,(Finset.mem_product.mp (Finset.mem_sigma.mp a).2).1⟩
  rintro ⟨g,e⟩
  obtain ⟨i,u⟩ := (T.expand_face H (T.index z) F.count F.exactCount).2 z |>.mpr ⟨g,rfl⟩
  exact ⟨⟨T.index z,w,i⟩,Finset.mem_sigma.mpr ⟨T.active_at F H r g,
    Finset.mem_product.mpr ⟨e,Finset.mem_univ _⟩⟩,u,rfl⟩

def readWork (L D : ℕ) :=
  ∑ j ∈ requests T F H r R,
    (unrankWork F H L (max L (4*D)) (T.inequalities H j.1) j.2.2.val +
      bitCharge (L+D+events (Fintype.card J)+1) (16*(events (Fintype.card J)+1)))

def perJob (F : Counter) (n L D : ℕ) :=
  unrankTime F L (max L (4*D)) (rowCap n) + bitCharge (L+D+events n+1) (16*(events n+1))

theorem read_time {L D : ℕ} (bound : H ≤ 2^L) (bits : T.bounded D) :
    readWork T F H r R L D ≤ total T F H r R * perJob F (Fintype.card J) L D := by
  rw [← requests_card,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.add_le_add (unrank_cost F bound (T.size_of_face H j.1)
    (T.query_fit bound bits j.1) _) le_rfl

theorem total_bound {L K : ℕ} (bound : H ≤ 2^L)
    (small : ∀ k ∈ T.live F H r, (R k).card ≤ K) :
    total T F H r R ≤ keyCap (Fintype.card J)*2^(4*(L+2))*K := by
  rw [mul_assoc]
  apply le_trans _ (Nat.mul_le_mul_right _ (T.live_bound F H r))
  rw [← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun k hk => Nat.mul_le_mul (count_size F bound _) (small _ hk)

end SmallCover.Draft.Scheme
