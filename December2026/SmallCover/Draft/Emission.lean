import SmallCover.Draft.Compiler

/-! Output size bounds count the full list, including repeated
rectangles. These estimates are independent of the graph's edges. -/
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1100000

variable {m k : ℕ}

theorem flat_bound {α β : Type} (l : List α) (f : α → List β) (b : ℕ)
    (h : ∀ a, (f a).length ≤ b) : (l.flatMap f).length ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,add_mul,one_mul,add_comm (_ * _)]
    exact Nat.add_le_add (h _) ih

theorem add_size {S T : Set Rect} (u : Listing S) (v : Listing T) :
    (u.add v).data.length = u.data.length + v.data.length := List.length_append

theorem many_bound {S : Fin k → Set Rect} (f : ∀ i, Listing (S i)) (b : ℕ)
    (h : ∀ i, (f i).data.length ≤ b) : (Listing.all f).data.length ≤ k*b := by
  simpa only [List.length_finRange] using
    flat_bound (List.finRange k) (fun i => (f i).data) b h

theorem strand_size (m l r : ℤ) (a b : Addr) (f v : ℤ → Addr) :
    (listStrand m a b l r f v).data.length = 6+(r-l).toNat := by
  simp only [listStrand,add_size,listArm,listPath,List.length_cons,List.length_nil,
    List.length_map,ints_length]
  omega

theorem run_bound {l r : ℤ} {a : ℤ → Addr} {edge : ℤ → Set Rect}
    {u : ∀ i, Listing (edge i)} {b : ℕ} (h : ∀ i, (u i).data.length ≤ b) :
    (listRun m l r a edge u).data.length ≤ 1+(r-l).toNat*b := by
  have g := flat_bound (ints (l+1) (r+1)) (fun i => (u i).data) b h
  rw [ints_length,show r+1-(l+1) = r-l by omega] at g
  simp only [listRun,List.length_cons]
  omega

theorem x_bound (m : ℕ) (j l r : ℤ) :
    (listX m j l r).data.length ≤ 1+(r-l).toNat*(6+2*m) := by
  unfold listX
  apply run_bound
  intro i
  rw [strand_size]
  omega

theorem y_bound (m : ℕ) (i l r : ℤ) :
    (listY m i l r).data.length ≤ 1+(r-l).toNat*(6+2*m) := by
  unfold listY
  apply run_bound
  intro j
  rw [strand_size]
  omega

theorem gate_size (m r t : ℤ) (c : Bool) : (listGate m r t c).data.length = 4 := by
  cases c <;> rfl

def frameBound (m k : ℕ) := 8 + (4*(120*k+40)+4)*(6+2*m)

theorem frame_bound {l r b t : ℤ} (c : Bool)
    (w : r-l ≤ 120*(k:ℤ)+40) (h : t-b ≤ 120*(k:ℤ)+40) :
    (listFrame m l r b t c).data.length ≤ frameBound m k := by
  have x (d : ℤ) : (listX m d (l+1) (r-1)).data.length ≤ 1+(120*k+40)*(6+2*m) :=
    (x_bound m d _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have y (d : ℤ) : (listY m d (b+1) (t-1)).data.length ≤ 1+(120*k+40)*(6+2*m) :=
    (y_bound m d _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have x1 := x b
  have x2 := x t
  have y1 := y l
  have y2 := y r
  simp only [listFrame,add_size,listUp,listDown,strand_size,gate_size,
    frameBound,add_mul (4*_) 4,mul_assoc 4]
  omega

theorem tester_bound (m : ℕ) (a b : ℤ) (ok : ℤ → ℤ → Prop) [DecidableRel ok] :
    (listGlued m a b ok).data.length ≤ (m+1)^4 + m^2 + 12 := by
  have lenC : (cornersOf (window m a b)).length = (m+1)^2 := by
    simp only [cornersOf,List.length_product,ints_length,window,pt,sq]
    congr 1 <;> omega
  have flat : (flatFaces (window m a b)).length ≤ (m+1)^4 := by
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_product,lenC,← pow_add]
  have fill : (fillList m a b ok).length ≤ m^2 := by
    simp only [fillList,List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_product,ints_length,show ((m:ℤ)+1-1).toNat = m by omega,sq]
  simp only [listGlued,add_size,listBranch,listArm,List.length_cons,List.length_nil,
    listTest,List.length_append]
  omega

end SmallCover.Draft.Mesh
