import SmallCover.Draft.SimpleReduction

/-! Explicit bounds on the length, coordinates and common denominator
of the simple-polygon reduction. Column expansion depends on the magnitude
of the old coordinates. For the graph construction this is polynomial. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh.Bars
open Set Filter Topology
set_option maxHeartbeats 1800000


variable {d : Drawing} {C : ℤ} {m k : ℕ}

def inside (d : Drawing) (C : ℤ) :=
  ∀ e ∈ d.faces, withinBox e (squareHull C)

theorem raw_size (f : List Rect) (h : ∀ e ∈ f, withinBox e (squareHull C)) :
    (f.flatMap verticals).length ≤ f.length * (2*C).toNat := by
  induction f with
  | nil => simp
  | cons e f ih =>
    have w := h e List.mem_cons_self
    simp only [withinBox,squareHull] at w
    have b := ih (fun t ht => h t (List.mem_cons_of_mem e ht))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    simp only [verticals,List.length_map,ints_length]
    omega

theorem strip_count (h : inside d C) :
    (strips d.faces).length ≤ d.faces.length * (2*C).toNat :=
  (normalize_size _).trans (raw_size _ h)

theorem lay_size (F : List Bar) : (lay F).length ≤ 2 * F.length := by
  rw [lay,List.length_append,List.length_map,List.length_map]
  have := bridges_size F
  omega

theorem simplify_inside (h : Suitable d) (b : inside d C) {e : Rect}
    (he : e ∈ (simplify d).faces) : valid e ∧ withinBox e (squareHull (8*C)) := by
  obtain ⟨sp,eq⟩ := strips_correct h.pos h.sep
  have t := build_tree sp (eq.symm ▸ h.con)
  have hm : e ∈ entries (simplify d).faces := he
  rw [simple_faces] at hm
  have ep := (layout_valid sp.toValid t.fin).2.1 _ hm
  have v : valid e := ⟨ep.1.le,ep.2.le⟩
  refine ⟨v,box_bounds v ?_⟩
  intro x hx
  let p : Plane := (x.1/8,x.2/8)
  have mul : (8*p.1,8*p.2) = x := by apply Prod.ext <;> dsimp [p] <;> ring
  have m : p ∈ unionOf (entries (strips d.faces)) := by
    apply stays_in t.links
    apply eighth.mpr
    rw [mul]
    exact mem_iUnion₂.mpr ⟨_,hm,hx⟩
  rw [eq] at m
  obtain ⟨f,hf,hp⟩ := mem_iUnion₂.mp m
  have sub := within_subset (b f hf) hp
  simp only [p,box,squareHull,mem_prod,mem_Icc] at sub ⊢
  push_cast at sub ⊢
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def stripBound (m k : ℕ) := emittedBound m k * (2*coordinateBound m k).toNat

theorem input_inside (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    inside (reduceGraph input k) (coordinateBound (max m 4) k) :=
  fun _ he => (emitted_coordinates input hk he).2

theorem simple_size (input : List (Fin m × Fin m)) (hk : 2 ≤ k) :
    (reduceSimple input k).faces.length ≤ 2*stripBound (max m 4) k := by
  apply (lay_size _).trans
  exact Nat.mul_le_mul_left _ ((strip_count (input_inside input hk)).trans
    (Nat.mul_le_mul_right _ (emitted_size input)))

theorem simple_coordinates (input : List (Fin m × Fin m)) (hk : 2 ≤ k)
    {e : Rect} (he : e ∈ (reduceSimple input k).faces) :
    valid e ∧ withinBox e (squareHull (8*coordinateBound (max m 4) k)) :=
  simplify_inside (graph_suitable input hk) (input_inside input hk) he

theorem simple_scale_limit (input : List (Fin m × Fin m)) :
    (reduceSimple input k).denominator ≤ 8*denominatorBound (max m 4) k :=
  mul_le_mul_of_nonneg_left (scale_limit input) (by decide)

end SmallCover.Draft.Mesh.Bars
