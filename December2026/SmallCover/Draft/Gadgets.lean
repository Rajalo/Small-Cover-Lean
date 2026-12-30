import SmallCover.Draft.Columns

/-! Section 5. Work at integral mesh scale. The finite constraint system
below is separated from the unverified global layout and realization of
its incidences by a polygon. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Gadgets

theorem snap {u : ℝ} {x D : ℤ} (hl : u ≤ x) (hr : (x : ℝ) < u + D) :
    ⌈u⌉ ≤ x ∧ x+1 ≤ ⌈u⌉ + D := by
  have h : x < ⌈u⌉ + D := by
    have h' : (x : ℝ) < (⌈u⌉ : ℝ) + D := by linarith [Int.le_ceil u]
    exact_mod_cast h'
  exact ⟨Int.ceil_le.mpr hl,by omega⟩

def reach (D : ℤ) (u : ℤ → ℤ) (j x : ℤ) := j*D+u j ≤ x ∧ x < j*D+u j+D

/-- After assignment of squares to roots, the controls force both bounds.
No assumption that the occupied addresses are consecutive. -/
theorem controls (m : ℤ) (hm : 4 ≤ m) (S : Finset ℤ) (u : ℤ → ℤ)
    (root : ∀ j ∈ S, -m*m < u j ∧ u j ≤ m*m)
    (west : ∀ i ∈ S, ∃ j ∈ S, reach (2*m*m) u j (i*(2*m*m)+m))
    (east : ∀ i ∈ S, ∃ j ∈ S, reach (2*m*m) u j (i*(2*m*m)+2*m*m-m-1)) :
    ∀ i ∈ S, -m ≤ u i ∧ u i ≤ m := by
  have hp : 0 ≤ 2*m*m := by nlinarith
  intro a ha
  constructor
  · by_contra! bad
    let B := S.filter fun i => u i < -m
    have hn : B.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,bad⟩⟩
    let i := B.max' hn
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp (show i ∈ B from Finset.max'_mem _ _)
    obtain ⟨j,hj,hl,hr⟩ := east i hi
    have hroot := (root j hj).2
    rcases lt_trichotomy j i with lt | rfl | gt
    · have h := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hp
      nlinarith
    · omega
    · have h := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hp
      have hbad : u j < -m := by nlinarith
      exact (not_le.mpr gt) (Finset.le_max' B j (Finset.mem_filter.mpr ⟨hj,hbad⟩))
  · by_contra! bad
    let B := S.filter fun i => m < u i
    have hn : B.Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,bad⟩⟩
    let i := B.min' hn
    obtain ⟨hi,hb⟩ := Finset.mem_filter.mp (show i ∈ B from Finset.min'_mem _ _)
    obtain ⟨j,hj,hl,hr⟩ := west i hi
    have hroot := (root j hj).1
    rcases lt_trichotomy j i with lt | rfl | gt
    · have h := mul_le_mul_of_nonneg_right (show j+1 ≤ i by omega) hp
      have hbad : m < u j := by nlinarith
      exact (not_le.mpr lt) (Finset.min'_le B j (Finset.mem_filter.mpr ⟨hj,hbad⟩))
    · omega
    · have h := mul_le_mul_of_nonneg_right (show i+1 ≤ j by omega) hp
      nlinarith

def link (m u v : ℤ) := ∀ j : ℤ, -m ≤ j → j < m → j < u ∨ v ≤ j

theorem straight {m u v : ℤ} (hu : -m ≤ u) (hv : v ≤ m) :
    link m u v ↔ v ≤ u := by
  constructor
  · intro h
    by_contra! bad
    have := h u hu (by omega)
    omega
  · intro h j hj hj'
    omega

theorem bend {m u u' v v' : ℤ} (h : -m ≤ min u u') (h' : max v v' ≤ m) :
    link m (min u u') (max v v') ↔ v ≤ u ∧ v ≤ u' ∧ v' ≤ u ∧ v' ≤ u' := by
  rw [straight h h']
  omega

theorem loop_constant (a : ℕ → ℤ) (n : ℕ) (close : a 0 = a n)
    (desc : ∀ i < n, a (i+1) ≤ a i) (j : ℕ) (hj : j ≤ n) : a j = a 0 := by
  have mono (i k : ℕ) (hik : i ≤ k) (hk : k ≤ n) : a k ≤ a i := by
    induction k, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (desc k hk).trans (ih (by omega))
  exact le_antisymm (mono 0 j (by omega) hj) (close.symm ▸ mono j n hj le_rfl : a 0 ≤ a j)

def readout (m p t u : ℤ) :=
  (∀ j : ℤ, 0 ≤ j → j ≤ m → j < t ∨ p ≤ j) ∧
  (∀ j : ℤ, -m ≤ j → j ≤ m → j+1 < p ∨ u ≤ j)

theorem read_bounds {m p t u : ℤ} (hp : 1 ≤ p) (hp' : p ≤ m) :
    readout m p t u ↔ p ≤ t ∧ u ≤ p-1 := by
  constructor
  · intro h
    have := h.1 (p-1) (by omega) (by omega)
    have := h.2 (p-1) (by omega) (by omega)
    omega
  · rintro ⟨h,h'⟩
    constructor <;> intro j hj hj' <;> omega

structure Test where
  t : ℤ
  u : ℤ
  s : ℤ
  r : ℤ
  ya : ℤ
  xb : ℤ
  xc : ℤ
  yd : ℤ

def routed (m p q : ℤ) (z : Test) :=
  readout m p z.t z.u ∧ readout m q z.s z.r ∧
  z.ya ≤ -z.t ∧ -z.xb ≤ z.r ∧ z.xc ≤ -z.s ∧ -z.yd ≤ z.u

def strips (z : Test) (a b : ℤ) :=
  -a < z.ya ∨ z.xb ≤ -b ∨ -b < z.xc ∨ z.yd ≤ -a

def canonical (p q : ℤ) : Test := ⟨p,p-1,q,q-1,-p,1-q,-q,1-p⟩

theorem read {m p q : ℤ} (hp : 1 ≤ p) (hp' : p ≤ m) (hq : 1 ≤ q) (hq' : q ≤ m)
    {z : Test} (hz : routed m p q z) :
    z.ya ≤ -p ∧ z.xb ≥ 1-q ∧ z.xc ≤ -q ∧ z.yd ≥ 1-p := by
  rw [routed,read_bounds hp hp',read_bounds hq hq'] at hz
  omega

theorem attain {m p q : ℤ} (hp : 1 ≤ p) (hp' : p ≤ m) (hq : 1 ≤ q) (hq' : q ≤ m) :
    routed m p q (canonical p q) := by
  rw [routed,read_bounds hp hp',read_bounds hq hq']
  simp only [canonical]
  omega

theorem unique_hole (p q a b : ℤ) :
    strips (canonical p q) a b ↔ (a,b) ≠ (p,q) := by
  simp only [strips, canonical, ne_eq, Prod.mk.injEq]
  omega

def Clique (G : ℤ → ℤ → Prop) (m k : ℕ) :=
  ∃ p : Fin k → ℤ, (∀ i, 1 ≤ p i ∧ p i ≤ m) ∧ Function.Injective p ∧
    ∀ i j, i ≠ j → G (p i) (p j)

def allowed {k : ℕ} (G : ℤ → ℤ → Prop) (i j : Fin k) (a b : ℤ) :=
  if i = j then a = b else G a b

def System (G : ℤ → ℤ → Prop) (m k : ℕ) :=
  ∃ (p q : Fin k → ℤ) (z : Fin k → Fin k → Test),
    (∀ i, 1 ≤ p i ∧ p i ≤ m) ∧ (∀ j, 1 ≤ q j ∧ q j ≤ m) ∧
    (∀ i j, routed m (p i) (q j) (z i j)) ∧
    ∀ i j (a b : ℤ), 1 ≤ a → a ≤ m → 1 ≤ b → b ≤ m → ¬allowed G i j a b → strips (z i j) a b

/-- Exact equivalence for the routed, finite pair-test system. -/
theorem pair_test (G : ℤ → ℤ → Prop) (irr : ∀ a, ¬G a a) (m k : ℕ) :
    System G m k ↔ Clique G m k := by
  constructor
  · rintro ⟨p,q,z,hp,hq,hr,hs⟩
    have ok (i j : Fin k) : allowed G i j (p i) (q j) := by
      by_contra bad
      have h := hs i j _ _ (hp i).1 (hp i).2 (hq j).1 (hq j).2 bad
      have := read (hp i).1 (hp i).2 (hq j).1 (hq j).2 (hr i j)
      unfold strips at h
      omega
    have eq (i) : p i = q i := by simpa [allowed] using ok i i
    have adj (i j) (ne : i ≠ j) : G (p i) (p j) := by
      rw [eq j]
      simpa [allowed,ne] using ok i j
    refine ⟨p,hp,?_,adj⟩
    intro i j h
    by_contra hne
    have hadj := adj i j hne
    rw [h] at hadj
    exact irr _ hadj
  · rintro ⟨p,hp,_,adj⟩
    refine ⟨p,p,fun i j => canonical (p i) (p j),hp,hp,
      fun i j => attain (hp i).1 (hp i).2 (hp j).1 (hp j).2,?_⟩
    intro i j a b _ _ _ _ bad
    apply (unique_hole _ _ _ _).mpr
    intro he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    apply bad
    unfold allowed
    split
    · next h => rw [h]
    · next h => exact adj _ _ h

end SmallCover.Draft.Gadgets
