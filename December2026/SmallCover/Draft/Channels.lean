import SmallCover.Draft.Jobs
import SmallCover.Draft.Finite

/-! Vertical channels with arbitrary height intervals. The budget
result works for every such choice, including an empty family. The
topology of cuts between the prescribed boundary cycles is separate. -/
noncomputable section
open scoped Classical
namespace SmallCover.Draft.Mesh
open Set Gadgets
variable {n m k K : ℕ} {G : ℤ → ℤ → Prop} {S : Set Rect}

def lo (i : Fin n) : ℝ := (4*((i.val:ℝ)+1)-1)/(16*((n:ℝ)+1))
def hi (i : Fin n) : ℝ := (4*((i.val:ℝ)+1)+1)/(16*((n:ℝ)+1))
def channel (a : Fin n → ℤ) (b t : Fin n → ℝ) (i : Fin n) : Set Plane :=
  Icc ((a i:ℝ)+lo i) ((a i:ℝ)+hi i) ×ˢ Icc (b i) (t i)
def slits (a : Fin n → ℤ) (b t : Fin n → ℝ) := ⋃ i, channel a b t i

theorem quarter (i : Fin n) : 0 < lo i ∧ lo i < hi i ∧ hi i < 1/4 := by
  have w : 0 < 16*((n:ℝ)+1) := by positivity
  have h : (i.val:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
  have p : (0:ℝ) ≤ i.val := by positivity
  unfold lo hi
  rw [lt_div_iff₀ w,div_lt_div_iff_of_pos_right w,div_lt_iff₀ w]
  exact ⟨by linarith,by linarith,by linarith⟩

theorem ordered_offsets {i j : Fin n} (h : i < j) : hi i < lo j := by
  have g : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
  unfold lo hi
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  linarith

theorem disjoint_slits (a : Fin n → ℤ) (b t : Fin n → ℝ) {i j : Fin n} (ne : i ≠ j) :
    Disjoint (channel a b t i) (channel a b t j) := by
  apply disjoint_left.mpr
  intro p hp hq
  obtain ⟨u,v⟩ := hp.1
  obtain ⟨w,z⟩ := hq.1
  have := quarter i
  have := quarter j
  rcases lt_trichotomy (a i) (a j) with l|e|r
  · have g : (a i:ℝ)+1 ≤ a j := by exact_mod_cast (show a i+1 ≤ a j by omega)
    linarith
  · rw [e] at u v
    rcases lt_or_gt_of_ne ne with l|r
    · linarith [ordered_offsets l]
    · linarith [ordered_offsets r]
  · have g : (a j:ℝ)+1 ≤ a i := by exact_mod_cast (show a j+1 ≤ a i by omega)
    linarith

theorem slit_facts (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    IsClosed (slits a b t) ∧ LeftQuarter (slits a b t) := by
  refine ⟨isClosed_iUnion_of_finite (fun _ => isClosed_Icc.prod isClosed_Icc),?_⟩
  intro p hp
  obtain ⟨i,g⟩ := mem_iUnion.mp hp
  obtain ⟨u,v⟩ := g.1
  have := quarter i
  exact ⟨a i,by linarith,by linarith⟩

theorem surviving_lines {P : Set Plane} (reg : closure (interior P) = P)
    (a : Fin n → ℤ) (b t : Fin n → ℝ)
    (j : ℤ) (s y : ℝ) (hs : 1/2 < s) (hs' : s < 1) :
    ((j:ℝ)+s,y) ∈ cut P (slits a b t) ↔ ((j:ℝ)+s,y) ∈ P := by
  constructor
  · exact fun h => (closure_mono (inter_subset_left (s:=interior P) (t:=(slits a b t)ᶜ))).trans
      reg.subset h
  intro h
  obtain ⟨closed,left⟩ := slit_facts a b t
  have avoid : ((j:ℝ)+s,y) ∉ slits a b t := by
    intro g
    obtain ⟨i,u,v⟩ := left _ g
    dsimp only at u v
    have h1 : i < j+1 := by exact_mod_cast (show (i:ℝ) < (j:ℝ)+1 by linarith)
    have h2 : j < i := by exact_mod_cast (show (j:ℝ) < i by linarith)
    omega
  unfold cut
  rw [inter_comm]
  exact closed.isOpen_compl.inter_closure ⟨avoid,reg.symm ▸ h⟩

theorem slit_budget (hk : 0 < K) (fin : S.Finite) (ord : ordered S)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) (d : ℤ) (L : ℕ) :
    HasBoxes d (cut (scaled K (material S)) (slits a b t)) L ↔
      HasBoxes d (scaled K (material S)) L := by
  obtain ⟨reg,cols⟩ := thick_properties hk fin ord
  obtain ⟨closed,left⟩ := slit_facts a b t
  exact cut_iff reg cols closed left d L

theorem tile_slits (hm : 4 ≤ m) (hk : 0 < k) (ir : ∀ a, ¬G a a)
    (a : Fin n → ℤ) (b t : Fin n → ℝ) :
    HasBoxes (side (len m) (blocks k).card)
      (cut (scaled (blocks k).card (tiles (points G m k))) (slits a b t)) (blocks k).card ↔
      Clique G m k := by
  have ord : ordered (tile '' points G m k) := by
    rintro _ ⟨z,_,rfl⟩
    dsimp [tile]
    omega
  exact (slit_budget (budget_pos hk) ((finite_points ..).image _) ord a b t _ _).trans
    (thick_tiles hm hk ir)

/-- Each hole has one parent. A parent hole must be strictly higher.
The exterior is represented by none. -/
def parentStep (next : Fin n → Option (Fin n)) (u v : Option (Fin n)) :=
  ∃ i, u = some i ∧ v = next i

theorem reaches_exterior (next : Fin n → Option (Fin n)) (height : Fin n → ℝ)
    (rise : ∀ i j, next i = some j → height i < height j) (i : Fin n) :
    Relation.ReflTransGen (parentStep next) (some i) none := by
  by_contra h
  let bad := Finset.univ.filter fun j : Fin n =>
    ¬Relation.ReflTransGen (parentStep next) (some j) none
  have ne : bad.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩⟩
  obtain ⟨j,hj,top⟩ := bad.exists_max_image height ne
  apply (Finset.mem_filter.mp hj).2
  apply Relation.ReflTransGen.head (b:=next j) (show parentStep next (some j) (next j) from ⟨j,rfl,rfl⟩)
  cases e : next j with
  | none => exact .refl
  | some l =>
    by_contra hn
    exact not_le_of_gt (rise j l e) (top l (Finset.mem_filter.mpr ⟨Finset.mem_univ l,hn⟩))
end SmallCover.Draft.Mesh
