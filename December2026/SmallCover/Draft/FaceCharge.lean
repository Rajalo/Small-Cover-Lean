import SmallCover.Draft.FaceTicket

/-! Total work for pricing a shift. Each possible key is counted. Only keys with positive count incur the cost of rank selection, the local routine and storage. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Reuse.Template
set_option maxHeartbeats 2200000

open Ray Lattice Finset
variable {J : Type} [Fintype J] (T : Template J) (F : Counter) {H L W : ℕ}
def events (j : ℕ) := (2*j+1)^4
def keyCap (j : ℕ) := 4*(2*events j+1)^3
def rowCap (j : ℕ) := 4+2*events j
def overhead (j L W K : ℕ) :=
  bitCharge (fmWidth (events j) W+L+K+1)
    (4096*(events j+1)*(keyCap j+1)*(K+1)^2)
def charge (H L W K : ℕ) (r : Ev J) (solve : Key J → ℕ) :=
  let rows := T.inequalities H
  let j := Fintype.card J
  (arrange univ.toList r T.matrix T.biasE W).work + overhead j L W K +
    (∑ k ∈ T.keys r, F.time H (rows k)) +
    ∑ k ∈ T.live F H r, (unrankWork F H L (max L (4*W)) (rows k) 0 + solve k)

def shiftTime (j L W K U : ℕ) :=
  arrangementTime (events j) W + overhead j L W K +
    keyCap j * cost F L (max L (4*W)) (rowCap j) +
    keyCap j * (unrankTime F L (max L (4*W)) (rowCap j) + U)

theorem pricing_time (r : Ev J) (h : H ≤ 2^L) (hb : T.bounded W)
    (K U : ℕ) (solve : Key J → ℕ) (s : ∀ k ∈ T.live F H r, solve k ≤ U) :
    T.charge F H L W K r solve ≤ shiftTime F (Fintype.card J) L W K U := by
  let j := Fintype.card J
  have e : (univ : Finset (Ev J)).toList.length ≤ events j := by
    rw [length_toList,card_univ]
    exact (Nat.le_succ _).trans (signEvents_card_bound (J:=J) 2)
  have a := (arrangement_cost _ r T.matrix T.biasE T.coefficients T.coeff_exact e hb.1 hb.2).1
  apply Nat.add_le_add
  · apply Nat.add_le_add (Nat.add_le_add a le_rfl)
    apply le_trans _ (Nat.mul_le_mul_right _ (T.keys_bound r))
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    exact fun k _ => count_cost F h (T.size_of_face H k) (T.query_fit h hb k)
  apply le_trans _ (Nat.mul_le_mul_right _ (T.live_bound F H r))
  rw [← smul_eq_mul (T.live F H r).card,← sum_const]
  exact sum_le_sum fun k hk => Nat.add_le_add
    (unrank_cost F h (T.size_of_face H k) (T.query_fit h hb k) _) (s _ hk)

end SmallCover.Draft.Reuse.Template
