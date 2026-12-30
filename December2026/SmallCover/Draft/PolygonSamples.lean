import SmallCover.Draft.PlaneSamples

/-! Add vertical lines at both endpoints of each edge, an auxiliary line x = 0, and the requested axis cuts. All three sign tests survive the reduction to indexed rational samples. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.OverlayProof
set_option maxHeartbeats 2200000

open Set Grid Ray Logic Exchange Reuse Grid.DistrictData Lattice
variable {n : ℕ} (E : Fin n → Edge) (L : Finset ℤ)
abbrev Tags (n : ℕ) (L : Finset ℤ) := Fin n ⊕ ((Fin n × Fin 2) ⊕ ((Fin 2 × ↥L) ⊕ Unit))
def start (n : ℕ) (L : Finset ℤ) : Tags n L := .inr (.inr (.inr ()))
def axis (i : Fin 2) (z : ℚ) : Equation := if i = 0 then ⟨1,0,-z⟩ else ⟨0,1,-z⟩
def rows : Tags n L → Equation
  | .inl i => ⟨nx (E i), ny (E i), bias (E i)⟩
  | .inr (.inl (i,v)) => axis 0 (E i v 0)
  | .inr (.inr (.inl (i,k))) => axis i k.val
  | .inr (.inr (.inr _)) => axis 0 0
abbrev IndexOf := Idx (rows E L) (start n L)
abbrev cell := zone (rows E L) (start n L)
abbrev pick := entry (rows E L) (start n L)
abbrev site := sample (rows E L) (start n L)

theorem tags_count : Fintype.card (Tags n L) = 3*n + 2*L.card + 1 := by
  simp [Tags]; ring
theorem axis_eval (i : Fin 2) (z : ℚ) (x : XY) :
    affineValue (form (axis i z)) (axis i z).c x = x i-z := by
  fin_cases i <;> simp [affineValue,axis,form,sub_eq_add_neg]

theorem axis_live (i : Fin 2) (z : ℚ) : ∃ v, form (axis i z) v ≠ 0 := by
  refine ⟨![1,1],?_⟩
  fin_cases i <;> simp [axis,form]

theorem rows_live (p : proper E) : ∀ i, ∃ v, form (rows E L i) v ≠ 0 := by
  rintro (i|⟨i,v⟩|⟨i,k⟩|u)
  · exact normal_live p i
  · exact axis_live 0 _
  · exact axis_live i _
  exact axis_live 0 _

theorem same {j : IndexOf E L} {x} (h : x ∈ cell E L j) (k : Tags n L) :
    affineSign (affineValue (form (rows E L k)) (rows E L k).c (site E L j)) =
    affineSign (affineValue (form (rows E L k)) (rows E L k).c x) :=
  ((AffineSign.holds_iff _ _).mp (sample_in _ _ j k)).trans ((AffineSign.holds_iff _ _).mp (h k)).symm

theorem compare {j : IndexOf E L} {x} (h : x ∈ cell E L j) {k : ℤ} (m : k ∈ L) (i : Fin 2) :
    ((k:ℚ) < pick E L j i.castSucc ↔ (k:ℝ) < x i) ∧ (pick E L j i.castSucc < (k:ℚ) ↔ x i < (k:ℝ)) := by
  have e := same E L h (.inr (.inr (.inl (i,⟨k,m⟩))))
  change affineSign (affineValue (form (axis i k)) (axis i k).c _) =
    affineSign (affineValue (form (axis i k)) (axis i k).c _) at e
  rw [axis_eval,axis_eval,Rat.cast_intCast] at e
  have u : ((pick E L j i.castSucc:ℚ):ℝ) = site E L j i := by fin_cases i <;> rfl
  rw [← u] at e
  have a := congrArg (fun t => t = AffineSign.positive) e
  have b := congrArg (fun t => t = AffineSign.negative) e
  simp only [← AffineSign.holds_iff,AffineSign.holds,sub_pos,sub_neg] at a b
  exact_mod_cast And.intro (eq_iff_iff.mp a) (eq_iff_iff.mp b)

end SmallCover.Draft.OverlayProof
