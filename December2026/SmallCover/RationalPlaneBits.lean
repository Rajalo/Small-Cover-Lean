import SmallCover.WordRamBounds

/-! A concrete rational-vertex to integer-plane coefficient bound.
The signed minors also define zero for degenerate triples; selecting a
noncollinear triple on each face is a separate input-conversion obligation. -/
open scoped BigOperators

namespace SmallCover

def rationalHomogeneous (p : Fin 3 → ℚ) : Fin 4 → ℤ :=
  ![(p 0).num*(p 1).den*(p 2).den,
    (p 1).num*(p 0).den*(p 2).den,
    (p 2).num*(p 0).den*(p 1).den,
    (p 0).den*(p 1).den*(p 2).den]

def integerTriplePlane (H : Matrix (Fin 3) (Fin 4) ℤ) : Fin 4 → ℤ :=
  ![Matrix.det (fun i j => H i (![1,2,3] j) : Matrix (Fin 3) (Fin 3) ℤ),
    -Matrix.det (fun i j => H i (![0,2,3] j) : Matrix (Fin 3) (Fin 3) ℤ),
    Matrix.det (fun i j => H i (![0,1,3] j) : Matrix (Fin 3) (Fin 3) ℤ),
    -Matrix.det (fun i j => H i (![0,1,2] j) : Matrix (Fin 3) (Fin 3) ℤ)]

def rationalTriplePlane (p : Fin 3 → Fin 3 → ℚ) : Fin 4 → ℤ :=
  integerTriplePlane (fun i => rationalHomogeneous (p i))

theorem integerTriplePlane_incident (H : Matrix (Fin 3) (Fin 4) ℤ) (i : Fin 3) :
    ∑ j, integerTriplePlane H j * H i j = 0 := by
  fin_cases i <;> simp [integerTriplePlane,Fin.sum_univ_succ,Matrix.det_fin_three] <;> ring

theorem integerTriplePlane_bound (H : Matrix (Fin 3) (Fin 4) ℤ) (B : ℕ)
    (hH : ∀ i j, |H i j| ≤ B) (j : Fin 4) :
    |integerTriplePlane H j| ≤ 6*(B : ℤ)^3 := by
  have hd (cols : Fin 3 → Fin 4) :
      |Matrix.det (fun i j => H i (cols j) : Matrix (Fin 3) (Fin 3) ℤ)| ≤ 6*(B : ℤ)^3 := by
    simpa using integer_det_bound (fun i j => H i (cols j)) B (fun i j => hH i (cols j))
  fin_cases j
  · exact hd ![1,2,3]
  · change |-Matrix.det (fun i j => H i (![0,2,3] j) : Matrix (Fin 3) (Fin 3) ℤ)| ≤ _
    rw [abs_neg]
    exact hd ![0,2,3]
  · exact hd ![0,1,3]
  · change |-Matrix.det (fun i j => H i (![0,1,2] j) : Matrix (Fin 3) (Fin 3) ℤ)| ≤ _
    rw [abs_neg]
    exact hd ![0,1,2]

theorem rationalHomogeneous_pos (p : Fin 3 → ℚ) : 0 < rationalHomogeneous p 3 := by
  simp only [rationalHomogeneous,Matrix.cons_val_three]
  exact mul_pos (mul_pos (by exact_mod_cast (p 0).den_pos)
    (by exact_mod_cast (p 1).den_pos)) (by exact_mod_cast (p 2).den_pos)

theorem rationalHomogeneous_coordinate (p : Fin 3 → ℚ) (j : Fin 3) :
    (rationalHomogeneous p j.castSucc : ℚ) = (rationalHomogeneous p 3 : ℚ)*p j := by
  have h (r : ℚ) : (r.den : ℚ)*r = r.num := by
    have hn : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
    have he := (div_eq_iff hn).mp r.num_div_den
    nlinarith
  fin_cases j <;> dsimp [rationalHomogeneous] <;> push_cast
  · linear_combination -(p 1).den*(p 2).den * h (p 0)
  · linear_combination -(p 0).den*(p 2).den * h (p 1)
  · linear_combination -(p 0).den*(p 1).den * h (p 2)

theorem rationalTriplePlane_incident (p : Fin 3 → Fin 3 → ℚ) (i : Fin 3) :
    (∑ j : Fin 3, (rationalTriplePlane p j.castSucc : ℚ)*p i j) +
      rationalTriplePlane p 3 = 0 := by
  have hz : (∑ j, (rationalTriplePlane p j : ℚ) * (rationalHomogeneous (p i) j : ℚ)) = 0 := by
    exact_mod_cast integerTriplePlane_incident (fun i => rationalHomogeneous (p i)) i
  have hc := rationalHomogeneous_coordinate (p i)
  have hp : (rationalHomogeneous (p i) 3 : ℚ) ≠ 0 := by
    exact ne_of_gt (by exact_mod_cast rationalHomogeneous_pos (p i))
  apply (mul_eq_zero.mp (show (rationalHomogeneous (p i) 3 : ℚ)*
    ((∑ j : Fin 3, (rationalTriplePlane p j.castSucc : ℚ)*p i j) +
      rationalTriplePlane p 3) = 0 from ?_)).resolve_left hp
  rw [Fin.sum_univ_castSucc] at hz
  change (∑ j : Fin 3, (rationalTriplePlane p j.castSucc : ℚ)*
    (rationalHomogeneous (p i) j.castSucc : ℚ)) +
    (rationalTriplePlane p 3 : ℚ)*(rationalHomogeneous (p i) 3 : ℚ) = 0 at hz
  simp_rw [hc] at hz
  rw [mul_add,Finset.mul_sum]
  convert hz using 1
  ring_nf

theorem rationalHomogeneous_bound (p : Fin 3 → ℚ) (bits : ℕ)
    (hn : ∀ j, |(p j).num| ≤ (2 : ℤ)^bits)
    (hd : ∀ j, ((p j).den : ℤ) ≤ (2 : ℤ)^bits) (j : Fin 4) :
    |rationalHomogeneous p j| ≤ (2 : ℤ)^(3*bits) := by
  have hb (a b c : ℤ) (ha : |a| ≤ (2 : ℤ)^bits)
      (hb : |b| ≤ (2 : ℤ)^bits) (hc : |c| ≤ (2 : ℤ)^bits) :
      |a*b*c| ≤ (2 : ℤ)^(3*bits) := by
    calc
      _ = |a| * |b| * |c| := by rw [abs_mul,abs_mul]
      _ ≤ (2 : ℤ)^bits * 2^bits * 2^bits := by gcongr
      _ = ((2 : ℤ)^bits)^3 := by ring
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have hd' (j : Fin 3) : |((p j).den : ℤ)| ≤ (2 : ℤ)^bits := by
    simpa using hd j
  fin_cases j
  · exact hb _ _ _ (hn 0) (hd' 1) (hd' 2)
  · exact hb _ _ _ (hn 1) (hd' 0) (hd' 2)
  · exact hb _ _ _ (hn 2) (hd' 0) (hd' 1)
  · exact hb _ _ _ (hd' 0) (hd' 1) (hd' 2)

theorem rationalTriplePlane_bits (p : Fin 3 → Fin 3 → ℚ) (bits : ℕ)
    (hn : ∀ i j, |(p i j).num| ≤ (2 : ℤ)^bits)
    (hd : ∀ i j, ((p i j).den : ℤ) ≤ (2 : ℤ)^bits) (j : Fin 4) :
    |rationalTriplePlane p j| ≤ (2 : ℤ)^(9*bits+3) := by
  have hh (i : Fin 3) (j : Fin 4) :
      |rationalHomogeneous (p i) j| ≤ (2^(3*bits) : ℕ) := by
    exact_mod_cast rationalHomogeneous_bound (p i) bits (hn i) (hd i) j
  calc
    _ ≤ 6*((2^(3*bits) : ℕ) : ℤ)^3 := integerTriplePlane_bound _ _ hh j
    _ = 6*(2 : ℤ)^(9*bits) := by push_cast; rw [← pow_mul]; congr 2; omega
    _ ≤ (2 : ℤ)^(9*bits+3) := by rw [pow_add]; norm_num; nlinarith [pow_pos (by norm_num : (0 : ℤ)<2) (9*bits)]

theorem rationalTriplePlane_ram (p : Fin 3 → Fin 3 → ℚ) (v out c : ℕ)
    (hn : ∀ i j, |(p i j).num| ≤ (2 : ℤ)^(c*ramWordWidth v out))
    (hd : ∀ i j, ((p i j).den : ℤ) ≤ (2 : ℤ)^(c*ramWordWidth v out)) (j : Fin 4) :
    |rationalTriplePlane p j| ≤ (2 : ℤ)^ramPlaneBits v out c :=
  rationalTriplePlane_bits p _ hn hd j

/-- The family of all ordered vertex triples. Its cubic size does not require
choosing face triples or deciding nondegeneracy. -/
def vertexTriplePlane {v : ℕ} (points : Fin v → Fin 3 → ℚ)
    (triple : Fin 3 → Fin v) : Fin 4 → ℤ :=
  rationalTriplePlane (fun i => points (triple i))

theorem vertexTriplePlane_count (v : ℕ) :
    Fintype.card (Fin 3 → Fin v) = v^3 := by simp

theorem vertexTriplePlane_bits {v : ℕ} (points : Fin v → Fin 3 → ℚ)
    (out c : ℕ)
    (hn : ∀ i j, |(points i j).num| ≤ (2 : ℤ)^(c*ramWordWidth v out))
    (hd : ∀ i j, ((points i j).den : ℤ) ≤ (2 : ℤ)^(c*ramWordWidth v out))
    (triple : Fin 3 → Fin v) (j : Fin 4) :
    |vertexTriplePlane points triple j| ≤ (2 : ℤ)^ramPlaneBits v out c :=
  rationalTriplePlane_ram _ v out c (fun i j => hn (triple i) j)
    (fun i j => hd (triple i) j) j

end SmallCover
