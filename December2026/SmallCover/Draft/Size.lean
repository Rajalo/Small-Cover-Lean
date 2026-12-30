import SmallCover.Draft.Emission

/-! A polynomial bound on the number of rectangles emitted by the
compiler and on their integer endpoints and common denominator. -/
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 2500000

def crossBound (m : ℕ) := (m+1)^4 + m^2 + 1000*(m+1)

theorem cross_bound (m : ℕ) (a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :
    (listCross m a b ok).data.length ≤ crossBound m := by
  have tx (j l r : ℤ) (h : r-l ≤ 5) :
      (listX m j l r).data.length ≤ 1+5*(6+2*m) :=
    (x_bound m j l r).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have ty (i l r : ℤ) (h : r-l ≤ 5) :
      (listY m i l r).data.length ≤ 1+5*(6+2*m) :=
    (y_bound m i l r).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have h0 := tester_bound m a b ok
  have h1 := ty (a+4) (b+2) (b+3) (by omega)
  have h2 := tx (b+1) (a+5) (a+7) (by omega)
  have h3 := tx (b+4) (a+2) (a+4) (by omega)
  have h4 := ty (a+1) (b+5) (b+7) (by omega)
  have h5 := ty (a+5) (b+4) (b+5) (by omega)
  have h6 := tx (b+6) (a+6) (a+8) (by omega)
  have h7 := ty (a+9) (b+1) (b+5) (by omega)
  have h8 := tx (b+3) (a+5) (a+6) (by omega)
  have h9 := ty (a+7) (b+4) (b+8) (by omega)
  have h10 := tx (b+9) (a+1) (a+6) (by omega)
  have h11 := tx b (a+7) (a+9) (by omega)
  have h12 := ty a (b+7) (b+9) (by omega)

  simp only [crossBound,listCross,add_size,listUp,listDown,list_readRow,list_readCol,
    list_jumpRow,list_jumpCol,strand_size,list_pin70,list_pin90,list_pin07,list_pin09,
    listPin,listArm,Listing.one,List.length_cons,List.length_nil]
  omega

def emittedBound (m k : ℕ) := k*(k*(frameBound m k + frameBound m k + crossBound m))

theorem station_bound {k : ℕ} (m : ℕ) (G : ℤ → ℤ → Prop) [DecidableRel G] (i j : Fin k) :
    (listStation G m i j).data.length ≤ frameBound m k + frameBound m k + crossBound m := by
  letI := allowedDecision G i j
  have a := limits i
  have b := limits j
  unfold span at a b
  simp only [listStation,add_size,listRows,listCols]
  apply Nat.add_le_add _ (cross_bound ..)
  apply Nat.add_le_add
  · apply frame_bound <;> (try unfold span) <;> omega
  · apply frame_bound <;> (try unfold span) <;> omega

theorem emitted_size {m k : ℕ} (input : List (Fin m × Fin m)) :
    (reduceGraph input k).faces.length ≤ emittedBound (max m 4) k := by
  letI := edgeDecision input.toFinset
  simp only [reduceGraph,compileEdges,List.length_map,emittedBound,listNetwork]
  exact many_bound _ _ (fun i => many_bound _ _ (fun j => station_bound _ _ i j))

def coordinateBound (m k : ℕ) := 8*((120*(k:ℤ)+41)^2)*radiusBound m k + 1
def denominatorBound (m k : ℕ) := 8*((120*(k:ℤ)+41)^2)*len m + 2

theorem budgetZ (k : ℕ) : ((blocks k).card:ℤ) ≤ (120*(k:ℤ)+41)^2 := by
  exact_mod_cast budget k

theorem scale_limit {m k : ℕ} (input : List (Fin m × Fin m)) :
    (reduceGraph input k).denominator ≤ denominatorBound (max m 4) k := by
  rw [reduceGraph,compiler_scale,width,side,denominatorBound]
  have g := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (budgetZ k) (show (0:ℤ) ≤ 8 by decide))
    (show 0 ≤ len (max m 4 : ℕ) by unfold len; positivity)
  omega

theorem expanded_within {m k : ℕ} {e : Rect} (h : withinBox e (squareHull (radiusBound m k))) :
    withinBox (thick (blocks k).card e) (squareHull (coordinateBound m k)) := by
  have a : 0 ≤ 8*((blocks k).card:ℤ) := by positivity
  have g : 8*((blocks k).card:ℤ)*radiusBound m k ≤
      8*((120*(k:ℤ)+41)^2)*radiusBound m k := by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (budgetZ k) (by decide))
      (by unfold radiusBound span len; positivity)
  simp only [withinBox,squareHull] at h
  have l := mul_le_mul_of_nonneg_left h.1 a
  have r := mul_le_mul_of_nonneg_left h.2.1 a
  have b := mul_le_mul_of_nonneg_left h.2.2.1 a
  have t := mul_le_mul_of_nonneg_left h.2.2.2 a
  rw [mul_neg] at l b
  simp only [withinBox,thick,squareHull,coordinateBound]
  omega

theorem emitted_coordinates {m k : ℕ} (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    {e : Rect} (he : e ∈ (reduceGraph input k).faces) :
    valid e ∧ withinBox e (squareHull (coordinateBound (max m 4) k)) := by
  change e ∈ {e | e ∈ (compileEdges input.toFinset k).faces} at he
  rw [compiler_faces] at he
  have hm : 4 ≤ max m 4 := by omega
  have hp : 0 < k := by omega
  have pos := positive_thick (blocks k).card (network_net (graphOf input.toFinset) hm hp).body.2.1 _ he
  refine ⟨⟨pos.1.le,pos.2.le⟩,?_⟩
  obtain ⟨f,hf,rfl⟩ := he
  exact expanded_within (drawing_bounds hm hp hf)
end SmallCover.Draft.Mesh
