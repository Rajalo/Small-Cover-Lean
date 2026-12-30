import SmallCover.Draft.FiniteGraph

/-! Uniform coordinate bounds, including no-instances. For bounding
the drawing only, let every vertex be adjacent to itself and every
other vertex. All changed faces lie in the small tester windows. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set
set_option maxHeartbeats 1000000

open Gadgets
variable {m k : ℕ} {G : ℤ → ℤ → Prop}

def permissive (_ _ : ℤ) := True

theorem constant_assignment (k : ℕ) (hm : 4 ≤ m) :
    ∃ x y, (assignments permissive k hm).accepts x y := by
  have big : 4 ≤ (m:ℤ) := by omega
  let p : Fin k → ℤ := fun _ => 1
  have hp (i : Fin k) : 1 ≤ p i ∧ p i ≤ m := by dsimp [p]; omega
  have good (i j : Fin k) : allowed permissive i j (p i) (p j) := by
    simp [allowed,permissive,p]
  obtain ⟨x,y,h,r,s,t⟩ := coloring big hp
  refine ⟨x,y,h,?_,p,hp,good,t⟩
  simp only [points,union_iff,all_iff]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · rintro _ ⟨a,ha,u,v,hc,rfl⟩
    exact ⟨a,ha,own big h a ha u v hc⟩
  · intro i
    exact loop_complete big h (grid_row i) (col:=false) (p:=p i) (by simp [p]) (r i)
  · intro j
    exact loop_complete big h (grid_col j) (col:=true) (p:=-p j) (by simp [p]) (s j)
  · intro i j
    exact ⟨union_iff.mp (read_complete big (hp i) (hp j) h (grid_patch i j) (t i j)),
      tester_complete big h (grid_patch i j) (t i j) (good i j)⟩

theorem shared_part {S T U : Set Rect} {e : Rect} {Q : Prop}
    (h : e ∈ S → e ∈ T ∨ Q) : e ∈ S ∪ U → e ∈ T ∪ U ∨ Q :=
  fun a => a.elim (fun b => (h b).imp Or.inl id) (fun b => .inl (.inr b))

theorem drawing_change {a b : ℤ} {ok alt : ℤ → ℤ → Prop} {e : Rect}
    (n : ℤ) : e ∈ crossing n a b ok → e ∈ crossing n a b alt ∨ withinBox e (window n a b) := by
  unfold crossing glued
  repeat' apply shared_part
  exact fun g => .inr g.2.1

def radiusBound (m k : ℕ) := (2*span k + 22)*len m
def squareHull (R : ℤ) : Rect := ((-R,-R),(R,R))

theorem axis_bound (hm : 4 ≤ m) {n : ℤ} (l : -span k-20 ≤ n) (r : n ≤ 2*span k+20)
    {d : ℤ} (hl : -(m:ℤ) ≤ d) (hr : d ≤ m) :
    -radiusBound m k ≤ n*len m+d ∧ n*len m+d+len m ≤ radiusBound m k := by
  have g := scale_bounds (m:=m) (by omega)
  have sp : 0 ≤ span k := by unfold span; omega
  have h := mul_le_mul_of_nonneg_right (show -(2*span k+22)+1 ≤ n by omega) g.2.2.le
  have h' := mul_le_mul_of_nonneg_right r g.2.2.le
  unfold radiusBound
  rw [add_mul,one_mul,neg_mul] at h
  have e : (2*span k+22)*len m = (2*span k+20)*len m + 2*len m := by ring
  omega

theorem footprint_bound (hm : 4 ≤ m) {x y : Signal} (h : bounded m (blocks k) x y)
    {a : Addr} (ha : a ∈ blocks k) :
    withinBox (footprint m (place m x y a)) (squareHull (radiusBound m k)) := by
  obtain ⟨l,r,u,v⟩ := h _ ha
  simp only [blocks,Finset.mem_filter,Finset.mem_product,axis,Finset.mem_Icc] at ha
  have b := axis_bound hm ha.1.1.1 ha.1.1.2 l r
  have c := axis_bound hm ha.1.2.1 ha.1.2.2 u v
  exact ⟨b.1,b.2,c.1,c.2⟩

theorem window_bound (hm : 4 ≤ m) (i j : Fin k) :
    withinBox (window m (o j) (o i)) (squareHull (radiusBound m k)) := by
  have := limits i
  have := limits j
  have h := axis_bound (k:=k) (n:=o j+5) (d:=-(m:ℤ)) hm (by omega) (by omega) le_rfl (by omega)
  have g := axis_bound (k:=k) (n:=o i+4) (d:=-(m:ℤ)) hm (by omega) (by omega) le_rfl (by omega)
  have := scale_bounds (m:=m) (by omega)
  simp only [window,squareHull,withinBox,pt]
  omega

theorem box_bounds {e f : Rect} (v : valid e) (h : box e ⊆ box f) : withinBox e f := by
  have g := h (corner_mem v)
  have t : realPt e.2 ∈ box e :=
    ⟨⟨Int.cast_le.mpr v.1,le_rfl⟩,Int.cast_le.mpr v.2,le_rfl⟩
  have w := h t
  exact ⟨Int.cast_le.mp g.1.1,Int.cast_le.mp w.1.2,Int.cast_le.mp g.2.1,Int.cast_le.mp w.2.2⟩

theorem drawing_bounds (hm : 4 ≤ m) (hk : 0 < k) {e : Rect} (g : e ∈ network G m k) :
    withinBox e (squareHull (radiusBound m k)) := by
  have common : e ∈ network permissive m k ∨ ∃ i j : Fin k, withinBox e (window m (o j) (o i)) := by
    obtain ⟨i,j,h⟩ := mem_iUnion₂.mp g
    rcases h with same|cross
    · exact .inl (mem_iUnion₂.mpr ⟨i,j,.inl same⟩)
    rcases drawing_change (alt:=allowed permissive i j) m cross with w|w
    · exact .inl (mem_iUnion₂.mpr ⟨i,j,.inr w⟩)
    · exact .inr ⟨i,j,w⟩
  rcases common with common|⟨i,j,w⟩
  · obtain ⟨x,y,h⟩ := constant_assignment k hm
    have N := network_net permissive hm hk
    obtain ⟨a,ha,T,_,he,r⟩ := N.realize h _ common
    apply box_bounds (N.body.2.1 _ common)
    exact (show box e ⊆ material T from fun _ z => mem_iUnion₂.mpr ⟨_,he,z⟩).trans
      (r.2.2.trans (within_subset (footprint_bound hm h.1 ha)))
  · exact within_trans w (window_bound hm i j)

end SmallCover.Draft.Mesh
