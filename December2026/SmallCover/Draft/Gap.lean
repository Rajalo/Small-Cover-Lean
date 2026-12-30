import SmallCover.Draft.Stars
/-! Section 3. Finite lattice avoidance, width checks, the auxiliary jobs and
the threshold transfer for replicated instances. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Stars

abbrev Lattice (J : ℕ) := Fin J × Fin J × Fin J
structure Plane where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  proper : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0

def onPlane {J : ℕ} (H : Plane) (x : Lattice J) : Prop :=
  H.a*x.1.val + H.b*x.2.1.val + H.c*x.2.2.val = H.d

theorem flat_count (J : ℕ) (H : Plane) :
    (Finset.univ.filter (onPlane (J:=J) H)).card ≤ J^2 := by
  let S := Finset.univ.filter (onPlane (J:=J) H)
  have inject (f : Lattice J → Fin J × Fin J) (hf : Set.InjOn f (S : Set (Lattice J))) :
      S.card ≤ J^2 := by
    have h := Finset.card_le_univ (S.image f)
    simpa only [Finset.card_image_of_injOn hf,Fintype.card_prod,Fintype.card_fin,pow_two] using h
  have he (x : Lattice J) (hx : x ∈ (S : Set (Lattice J))) : onPlane H x :=
    (Finset.mem_filter.mp hx).2
  rcases H.proper with ha|hb|hc
  · apply inject (fun x => x.2)
    rintro ⟨i,j,k⟩ hx ⟨i',j',k'⟩ hy eq
    change (j,k) = (j',k') at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have h := he _ hx
    have g := he _ hy
    simp only [onPlane] at h g
    have hi : (i.val:ℝ) = i'.val := mul_left_cancel₀ ha (by linarith)
    rw [show i = i' from Fin.ext (by exact_mod_cast hi)]
  · apply inject (fun x => (x.1,x.2.2))
    rintro ⟨i,j,k⟩ hx ⟨i',j',k'⟩ hy eq
    change (i,k) = (i',k') at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have h := he _ hx
    have g := he _ hy
    simp only [onPlane] at h g
    have hj : (j.val:ℝ) = j'.val := mul_left_cancel₀ hb (by linarith)
    rw [show j = j' from Fin.ext (by exact_mod_cast hj)]
  · apply inject (fun x => (x.1,x.2.1))
    rintro ⟨i,j,k⟩ hx ⟨i',j',k'⟩ hy eq
    change (i,j) = (i',j') at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    have h := he _ hx
    have g := he _ hy
    simp only [onPlane] at h g
    have hk : (k.val:ℝ) = k'.val := mul_left_cancel₀ hc (by linarith)
    rw [show k = k' from Fin.ext (by exact_mod_cast hk)]

theorem lattice_avoid (J : ℕ) (F : Finset Plane) (h : F.card < J) :
    ∃ x : Lattice J, ∀ H ∈ F, ¬onPlane H x := by
  let bad := F.biUnion fun H => Finset.univ.filter (onPlane (J:=J) H)
  have count : bad.card < (Finset.univ : Finset (Lattice J)).card := calc
    _ ≤ ∑ H ∈ F, (Finset.univ.filter (onPlane (J:=J) H)).card := Finset.card_biUnion_le
    _ ≤ ∑ _H ∈ F, J^2 := Finset.sum_le_sum fun H _ => flat_count J H
    _ = F.card*J^2 := by simp
    _ < J*J^2 := Nat.mul_lt_mul_of_pos_right h (pow_pos (by omega : 0 < J) 2)
    _ = _ := by simp [Lattice,pow_two]
  by_contra! miss
  have hsub : Finset.univ ⊆ bad := by
    intro x _
    obtain ⟨H,hH,hx⟩ := miss x
    exact Finset.mem_biUnion.mpr ⟨H,hH,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩⟩
  exact (not_le.mpr count) (Finset.card_le_card hsub)

theorem margins {ε : ℝ} (hp : 0 < ε) (he : ε ≤ 1/16) (i : ℕ)
    (hi : (i:ℝ) ≤ 1/(8*ε)) :
    start ε i < 0 ∧ 1/4 < start ε i + 1-ε ∧
    1-ε+4*(ε/100) < 1 ∧ 7/8+4*(ε/100) < 1 ∧ 9/8+5/8+4*(ε/100) < 2 := by
  rw [le_div_iff₀ (by positivity : 0 < 8*ε)] at hi
  unfold start
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i) hp.le
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Abstract assembly, distinguishing points of stems from points covered
by a class/direction auxiliary job. Legality of each job is an input. -/
theorem assembly {E V X : Type} (H : E → Class → V) (S : Finset (Class × V))
    (C : Finset Class) (P : Set X) (starJob : Class × V → Set X)
    (extra : Class × Fin 3 → Set X) (legal : Set X → Prop)
    (cover : VC H S) (hstar : ∀ v ∈ S, legal (starJob v))
    (hex : ∀ c ∈ C, ∀ d, legal (extra (c,d)))
    (material : ∀ x ∈ P, (∃ e, ∀ c, x ∈ starJob (c,H e c)) ∨
      ∃ c ∈ C, ∃ d, x ∈ extra (c,d)) :
    ∃ T : Finset (Set X), T.card ≤ S.card+3*C.card ∧
      (∀ A ∈ T, legal A) ∧ ∀ x ∈ P, ∃ A ∈ T, x ∈ A := by
  let D := C.product (Finset.univ : Finset (Fin 3))
  refine ⟨S.image starJob ∪ D.image extra,?_,?_,?_⟩
  · apply (Finset.card_union_le _ _).trans
    have h : D.card = 3*C.card := by simp [D,Nat.mul_comm]
    rw [← h]
    exact Nat.add_le_add Finset.card_image_le Finset.card_image_le
  · intro A ha
    rcases Finset.mem_union.mp ha with h|h
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact hstar v hv
    obtain ⟨⟨c,d⟩,hc,rfl⟩ := Finset.mem_image.mp h
    exact hex c (Finset.mem_product.mp hc).1 d
  · intro x hx
    rcases material x hx with ⟨e,h⟩|⟨c,hc,d,h⟩
    · obtain ⟨c,hc⟩ := cover e
      exact ⟨_,Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc),h c⟩
    exact ⟨_,Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_product.mpr ⟨hc,Finset.mem_univ d⟩)),h⟩

/-- The number of copies is chosen uniformly for all nonempty instances.
This is the numerical gap implication, separate from an NP-hardness theorem. -/
theorem replicated_gap (α β k : ℝ) (gap : α < β) :
    ∃ r : ℕ, 0 < r ∧ ∀ (τ : ℝ), 1 ≤ τ → ∀ cost : Fin r → ℕ,
      (∑ i, (cost i : ℝ)) ≤ α * ((r:ℝ)*τ+3*k) →
      ∃ i, (cost i : ℝ) < β*τ := by
  obtain ⟨r,hr,h⟩ := amplify (k:=k) gap (τ:=1) le_rfl
  refine ⟨r,hr,?_⟩
  intro τ ht cost total
  have pos : 0 ≤ (β-α)*(r:ℝ) := mul_nonneg (sub_nonneg.mpr gap.le) (by positivity)
  by_contra! bad
  have hsum := (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => bad i)).trans total
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  nlinarith [mul_le_mul_of_nonneg_left ht pos]
end SmallCover.Draft.Stars
