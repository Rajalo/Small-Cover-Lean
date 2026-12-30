import SmallCover.Draft.VolumeMargin

/-! A shared point forces a small barycentric coefficient at every endpoint missing from the other edge. The same estimate isolates the tips. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars
set_option maxHeartbeats 2200000

open Set Metric
variable {N : Type} {s : Finset N} {p : N → Space} {D : ℤ} {a b c d : N}
    {x y z : Space} {r ρ : ℝ}

theorem near_swap (h : near r x y) : near r y x :=
  fun j => by rw [abs_sub_comm]; exact h j
theorem near_sum {t : ℝ} (h : near r x y) (g : near t y z) : near (r+t) x z :=
  fun j => (abs_sub_le _ (y j) _).trans (add_le_add (h j) (g j))

theorem Margin.coeff (m : Margin s p D) (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hd : d ∈ s) (ab : a ≠ b) (cd : c ≠ d) (na : d ≠ a) (nb : d ≠ b)
    (hx : x ∈ segment ℝ (p a) (p b)) {u t : ℝ} (ht : 0 ≤ t) (eq : u+t = 1)
    (e : near r (u • p c + t • p d) x) : t ≤ 96*r*(D:ℝ)^3 := by
  obtain ⟨w,hw,hw',gap⟩ := m.cut _ ha _ hb _ hc _ hd ab.symm na nb cd.symm
  have bd := vol_change (m.size _ ha) (m.size _ hb) hw e
  rw [vol_edge hx,sub_zero,vol_combo _ _ _ _ _ _ _ eq,hw',mul_zero,zero_add,abs_mul,
    abs_of_nonneg ht] at bd
  have dp : (0:ℝ) < D := by exact_mod_cast m.pos
  calc
    _ ≤ t * (|vol (p a) (p b) w (p d)| * (D:ℝ)^3) := le_mul_of_one_le_right ht gap
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right bd (by positivity)

structure SafeWidth (D : ℤ) (r ρ : ℝ) : Prop where
  pos : 0 < r
  thin : r < ρ
  short : 96*(r+r)*(D:ℝ)^3 < 1/2
  close : r+4*(96*(r+r)*(D:ℝ)^3) ≤ ρ

theorem Margin.isolate (m : Margin s p D) (safe : SafeWidth D r ρ) (ha : a ∈ s)
    (hb : b ∈ s) (hd : d ∈ s) (ab : a ≠ b) (hx : x ∈ segment ℝ (p a) (p b))
    (e : near (r+r) (p d) x) : d = a ∨ d = b := by
  by_contra! bad
  have f := m.coeff ha hb ha hd ab bad.1.symm bad.1 bad.2 hx
    (u:=0) (t:=1) zero_le_one (zero_add _) (by simpa using e)
  linarith [safe.short]

theorem Margin.contact (m : Margin s p D) (safe : SafeWidth D r ρ) (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (ab : a ≠ b) (cd : c ≠ d)
    (hx : x ∈ segment ℝ (p a) (p b)) (hy : y ∈ segment ℝ (p c) (p d))
    (zx : near r z x) (zy : near r z y) (na : d ≠ a) (nb : d ≠ b) :
    (c = a ∨ c = b) ∧ near ρ z (p c) := by
  obtain ⟨u,t,hu,ht,eq,rfl⟩ := hy
  have h := near_sum (near_swap zy) zx
  have bd := m.coeff ha hb hc hd ab cd na nb hx ht eq h
  constructor
  · by_contra! bad
    rw [add_comm (u • _) _] at h
    have f := m.coeff ha hb hd hc ab cd.symm bad.1 bad.2 hx hu (by linarith) h
    linarith [safe.short]
  have ty : near (4*t) (u • p c + t • p d) (p c) := by
    intro j
    rw [show u = 1-t by linarith]
    simp only [Pi.add_apply, Pi.smul_apply,smul_eq_mul]
    rw [show (1-t)*p c j+t*p d j-p c j = (p d j-p c j)*t by ring,
      abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_right (small_gap (m.size _ hd) (m.size _ hc) _) ht
  intro j
  exact (near_sum zy ty j).trans (by linarith [safe.close])

theorem Margin.common (m : Margin s p D) (safe : SafeWidth D r ρ) (ha : a ∈ s)
    (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s) (ab : a ≠ b) (cd : c ≠ d)
    (diff : ¬(a = c ∧ b = d)) (opp : ¬(a = d ∧ b = c))
    (hx : x ∈ segment ℝ (p a) (p b)) (hy : y ∈ segment ℝ (p c) (p d))
    (zx : near r z x) (zy : near r z y) :
    ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ near ρ z (p v) := by
  by_cases hh : c = a ∨ c = b
  · have g : d ≠ a ∧ d ≠ b := by
      rcases hh with rfl|rfl
      · exact ⟨cd.symm,fun e => diff ⟨rfl,e.symm⟩⟩
      exact ⟨fun e => opp ⟨e.symm,rfl⟩,cd.symm⟩
    exact ⟨c,hh,Or.inl rfl,(m.contact safe ha hb hc hd ab cd hx hy zx zy g.1 g.2).2⟩
  push_neg at hh
  rw [segment_symm] at hy
  obtain ⟨mem,e⟩ := m.contact safe ha hb hd hc ab cd.symm hx hy zx zy hh.1 hh.2
  exact ⟨d,mem,Or.inr rfl,e⟩

end SmallCover.Draft.Stars
