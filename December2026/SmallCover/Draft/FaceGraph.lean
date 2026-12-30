import SmallCover.Draft.Voxels

/-! Face graph theorem for Lemmas 17 and 18. Two distinct atoms
are linked only across the interior of a common grid face, inside
an open ball of material, with the two local sides in the respective atoms. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Grid
open Set Metric Relation
set_option maxHeartbeats 1300000

variable {d : ℕ} {x y z p q : Pt d} {S : Set (Pt d)} {r : ℝ}

def across (a b : Index d) (x : Pt d) :=
  ∃ t, ((a t + 1 = b t ∧ x t = b t) ∨ (b t + 1 = a t ∧ x t = a t)) ∧
    ∀ j, j ≠ t → a j = b j ∧ (a j:ℝ) < x j ∧ x j < a j + (1:ℝ)

theorem grid_index {n : ℤ} {u : ℝ} (lo : (n:ℝ) ≤ u) (hi : u ≤ n+1)
    (h : (⌊u⌋:ℝ) < u) : ⌊u⌋ = n := by
  have g : ⌊u⌋ < n+1 := by exact_mod_cast (show (⌊u⌋:ℝ) < (n:ℝ)+1 from h.trans_le hi)
  have := Int.le_floor.mpr lo
  omega

theorem single_wall {a b : Index d} (ha : bounds a x) (hb : bounds b x)
    (hx : x ∈ safe d) (ne : a ≠ b) : across a b x := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ne
  have bad : ¬ (⌊x t⌋:ℝ) < x t := fun h => ht
    ((grid_index (ha t).1 (ha t).2 h).symm.trans (grid_index (hb t).1 (hb t).2 h))
  refine ⟨t,?_,?_⟩
  · have l : a t ≤ b t + 1 := by exact_mod_cast (ha t).1.trans (hb t).2
    have r : b t ≤ a t + 1 := by exact_mod_cast (hb t).1.trans (ha t).2
    rcases lt_or_gt_of_ne ht with g|g
    · have e : a t + 1 = b t := by omega
      exact .inl ⟨e,le_antisymm ((ha t).2.trans_eq (by exact_mod_cast e)) (hb t).1⟩
    · have e : b t + 1 = a t := by omega
      exact .inr ⟨e,le_antisymm ((hb t).2.trans_eq (by exact_mod_cast e)) (ha t).1⟩
  · intro j g
    have h := (hx j t g).resolve_right bad
    have u := grid_index (ha j).1 (ha j).2 h
    have v := grid_index (hb j).1 (hb j).2 h
    exact ⟨u.symm.trans v,by rw [← u]; exact h,by rw [← u]; exact Int.lt_floor_add_one _⟩

variable {I : Type*} {A : I → Set (Pt d)} {k : I → Index d} {i j : I}

def faceEdge (S : Set (Pt d)) (k : I → Index d) (A : I → Set (Pt d)) (i j : I) :=
  ∃ x : Pt d, across (k i) (k j) x ∧ x ∈ closure (A i) ∧ x ∈ closure (A j) ∧
    ∃ r > 0, ball x r ⊆ S ∧
      ball x r ∩ win 0 (k i) ⊆ A i ∧ ball x r ∩ win 0 (k j) ⊆ A j

theorem Atoms.to_face (h : Atoms S k A) (op : IsOpen S)
    (g : Glue.Adj (S ∩ safe d) A i j) : ReflTransGen (faceEdge S k A) i j := by
  obtain ⟨w,⟨hw,sw⟩,hi,hj⟩ := g
  by_cases e : k i = k j
  · rw [h.common_voxel op hw hi hj e]
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op _ hw
  exact .single ⟨w,single_wall (h.limits hi) (h.limits hj) sw e,hi,hj,
    r,hr,sub,h.fill hi hr sub,h.fill hj hr sub⟩

theorem face_inside (g : faceEdge S k A i j) : Glue.Adj S A i j := by
  obtain ⟨w,_,hi,hj,_,hr,sub,_⟩ := g
  exact ⟨w,sub (mem_ball_self hr),hi,hj⟩

theorem expand_edges {R T : I → I → Prop}
    (step : ∀ a b, R a b → ReflTransGen T a b)
    (path : ReflTransGen R i j) : ReflTransGen T i j := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.trans (step _ _ e)

variable [Fintype I]

theorem contact_faces (h : Atoms S k A) (op : IsOpen S) (g : Glue.Adj S A i j) :
    ReflTransGen (faceEdge S k A) i j :=
  expand_edges (fun _ _ => h.to_face op)
    (bypass_corner op h.inside_off h.connected (h.dense op) g)

theorem face_components (h : Atoms S k A) (op : IsOpen S)
    (hx : x ∈ S ∩ closure (A i)) (hy : y ∈ S ∩ closure (A j)) :
    y ∈ connectedComponentIn S x ↔ ReflTransGen (faceEdge S k A) i j := by
  rw [Glue.components S A (fun a _ hp => (h.inside a hp).1) h.connected (h.dense op) hx hy]
  exact ⟨expand_edges (fun _ _ => contact_faces h op), ReflTransGen.mono (fun _ _ => face_inside)⟩

end SmallCover.Draft.Grid
