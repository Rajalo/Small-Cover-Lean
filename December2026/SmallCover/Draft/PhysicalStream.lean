import SmallCover.Draft.ScaleMesh

/-! The manufactured coordinate system is scaling followed by the verified shift. The shift is computed on the rescaled input, without rounding the vertices. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Clip.Position
set_option maxHeartbeats 2200000

open Set Grid Events Stars Scheme
open Cursor
variable {b m : ℕ} {M : Fin m → Grid.Triple} {P U : Set Space}

def translation (M : Fin m → Grid.Triple) (b : ℕ) : Space :=
  fun i => offset (rescale b ∘ M) i / b
def setup (M : Fin m → Grid.Triple) (p : 0 < b) := zoom (translation M b) p

theorem actual_move (M : Fin m → Grid.Triple) (p : 0 < b) (U : Set Space) :
    move (rescale b ∘ M) (zoom 0 p '' U) = setup M p '' U := by
  have e (y : Space) : setup M p y + offset (rescale b ∘ M) = zoom 0 p y := by
    funext i
    have nz : (b:ℝ) ≠ 0 := by positivity
    change (b:ℝ)*(y i-offset (rescale b ∘ M) i/b)+offset (rescale b ∘ M) i = b*(y i-0)
    rw [mul_sub,mul_div_cancel₀ _ nz,sub_add_cancel,sub_zero]
  ext z
  obtain ⟨y,rfl⟩ := (setup M p).surjective z
  change setup M p y + offset (rescale b ∘ M) ∈ zoom 0 p '' U ↔ _
  rw [e,(zoom 0 p).injective.mem_set_image,(setup M p).injective.mem_set_image]

theorem setup_regular (M : Fin m → Grid.Triple) (p : 0 < b) (reg : closure (interior P) = P) :
    closure (interior (setup M p '' P)) = setup M p '' P := by
  rw [← Homeomorph.image_interior,← Homeomorph.image_closure,reg]

theorem setup_cover (M : Fin m → Grid.Triple) (p : 0 < b) {O : Finset (Set Space)}
    (old : ∀ A ∈ O, Good P 1 A) (cov : P ⊆ covered O) :
    let Q := O.image fun A => setup M p '' A
    Q.card ≤ O.card ∧ (∀ A ∈ Q, Good (setup M p '' P) b A) ∧ setup M p '' P ⊆ covered Q := by
  intro Q
  refine ⟨Finset.card_image_le,?_,?_⟩
  · intro A h
    obtain ⟨A,g,rfl⟩ := Finset.mem_image.mp h
    exact zoom_good _ p (old _ g)
  rintro _ ⟨x,h,rfl⟩
  obtain ⟨A,g,v⟩ := mem_iUnion₂.mp (cov h)
  exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ g,mem_image_of_mem (setup M p) v⟩

theorem total_delay (C : Cutter) {n K : ℕ} (pos : 0 < n) (hb : 0 < b) (k : 0 < K) :
    (8*K+1)*(factor C*baseTime n b)+(b+1)^3*K ≤ K*delay C n b := by
  let T := baseTime n b
  have f : 1 ≤ factor C := Nat.succ_pos _
  have td : b^3 ≤ T := by
    have v : b^3 ≤ b^6 := Nat.pow_le_pow_right hb (by decide)
    exact v.trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have v : (b+1)^3 ≤ 8*(factor C*T) := by
    calc
      _ ≤ (2*b)^3 := Nat.pow_le_pow_left (by omega) _
      _ = 8*b^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (td.trans (Nat.le_mul_of_pos_left _ f))
  have e : 8*K+1 ≤ 9*K := by omega
  refine (Nat.add_le_add (Nat.mul_le_mul_right _ e) (Nat.mul_le_mul_right _ v)).trans ?_
  change 9*K*(factor C*T)+8*(factor C*T)*K ≤ K*((28*factor C+1)*T)
  nlinarith [Nat.zero_le (K*(factor C*T)),Nat.zero_le (K*T)]

end SmallCover.Draft.Clip.Position
